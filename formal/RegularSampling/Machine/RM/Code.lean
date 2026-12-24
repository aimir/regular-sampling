/-
  M5, layer F2: structured register-machine programs.

  `Code r` has deterministic steps (`op`), coin steps (`rnd`), sequencing, a test step followed by a branch
  (`ite`), and while loops (`loop`: a test step, then the body and repeat, or exit). Its denotation `den` is a
  `Rand` program on the column list; every step declares `work 1 width`, so with size exponent `1` a step costs
  `width + 1` and a coin `1` more. `compile` lays the code out as a flat program (`RM/Core.lean`), with a final
  `halt`. `contV` and `costV` are the value and cost of finishing a fragment from an inner program counter; they are
  the potential functions in the proof (`RM/CodeSem.lean`) that the flat machine realizes `den`.
-/
import RegularSampling.Machine.RM.Core
import RegularSampling.Prob.Calculus

namespace RegularSampling

namespace RM

open scoped ENNReal

variable {r : ℕ}

/-- Apply a column transducer to a configuration's columns. -/
def ColOp.apply (o : ColOp r) (cols : List (Col r)) : List (Col r) := o.out o.start cols

/-- The final state of a column transducer on the columns. -/
def ColOp.final (o : ColOp r) (cols : List (Col r)) : OpSt r := o.run o.start cols

/-- Structured programs. -/
inductive Code (r : ℕ) where
  | op (o : ColOp r)
  | rnd (o : Bool → ColOp r)
  | seq (c₁ c₂ : Code r)
  | ite (t : ColOp r) (acc : OpSt r → Bool) (c₁ c₂ : Code r)
  | loop (pre : Code r) (t : ColOp r) (acc : OpSt r → Bool) (c : Code r)

namespace Code

/-- The number of flat instructions. -/
def size : Code r → ℕ
  | op _ => 1
  | rnd _ => 1
  | seq c₁ c₂ => c₁.size + c₂.size
  | ite _ _ c₁ c₂ => 1 + c₁.size + c₂.size
  | loop pre _ _ c => pre.size + 1 + c.size

theorem size_pos : ∀ C : Code r, 0 < C.size
  | op _ => by simp [size]
  | rnd _ => by simp [size]
  | seq c₁ _ => by have := size_pos c₁; simp only [size]; omega
  | ite _ _ _ _ => by simp only [size]; omega
  | loop _ _ _ _ => by simp only [size]; omega

/-- A program counter from an address. -/
def toPc (P n : ℕ) : Fin (2 ^ P) := ⟨n % 2 ^ P, Nat.mod_lt _ (by positivity)⟩

/-- The flat instruction at address `pc` of the fragment `C` laid out from address `a`, exiting to `e`. -/
def instrAt (P : ℕ) : Code r → ℕ → ℕ → ℕ → Instr r P
  | op o, _, e, _ => .step ⟨fun _ => o, fun _ _ => toPc P e⟩
  | rnd o, _, e, _ => .step ⟨o, fun _ _ => toPc P e⟩
  | seq c₁ c₂, a, e, pc =>
    if pc < a + c₁.size then instrAt P c₁ a (a + c₁.size) pc else instrAt P c₂ (a + c₁.size) e pc
  | ite t acc c₁ c₂, a, e, pc =>
    if pc = a then .step ⟨fun _ => t, fun _ q => if acc q then toPc P (a + 1) else toPc P (a + 1 + c₁.size)⟩
    else if pc < a + 1 + c₁.size then instrAt P c₁ (a + 1) e pc else instrAt P c₂ (a + 1 + c₁.size) e pc
  | loop pre t acc c, a, e, pc =>
    if pc < a + pre.size then instrAt P pre a (a + pre.size) pc
    else if pc = a + pre.size then
      .step ⟨fun _ => t, fun _ q => if acc q then toPc P (a + pre.size + 1) else toPc P e⟩
    else instrAt P c (a + pre.size + 1) a pc

/-- The flat program of `C` with output register `o`: `C` at address `0`, then `halt o`. -/
def compile (C : Code r) (o : Fin r) (P : ℕ) : Prog r P :=
  ⟨fun pc => if pc.val < C.size then instrAt P C 0 C.size pc.val else .halt o, Fin.pos o⟩

/-- The denotation. -/
noncomputable def den : Code r → List (Col r) → Rand (List (Col r))
  | op o, cols => .bind (.work 1 cols.length) fun _ => .pure (o.apply cols)
  | rnd o, cols => .bind (.work 1 cols.length) fun _ => .bind .coin fun b => .pure ((o b).apply cols)
  | seq c₁ c₂, cols => .bind (c₁.den cols) c₂.den
  | ite t acc c₁ c₂, cols => .bind (.work 1 cols.length) fun _ =>
    if acc (t.final cols) then c₁.den (t.apply cols) else c₂.den (t.apply cols)
  | loop pre t acc c, cols => .iter cols fun x => .bind (pre.den x) fun x' => .bind (.work 1 x'.length) fun _ =>
    if acc (t.final x') then Rand.map .inl (c.den (t.apply x')) else .pure (.inr (t.apply x'))

/-- The expected value of `G` at exit when the fragment laid out from `a` is started at `pc`. -/
noncomputable def contV : Code r → ℕ → ℕ → (List (Col r) → ℝ≥0∞) → List (Col r) → ℝ≥0∞
  | op o, _, _, G, cols => G (o.apply cols)
  | rnd o, _, _, G, cols => 2⁻¹ * G ((o false).apply cols) + 2⁻¹ * G ((o true).apply cols)
  | seq c₁ c₂, a, pc, G, cols =>
    if pc < a + c₁.size then contV c₁ a pc (fun x => contV c₂ (a + c₁.size) (a + c₁.size) G x) cols
    else contV c₂ (a + c₁.size) pc G cols
  | ite t acc c₁ c₂, a, pc, G, cols =>
    if pc = a then
      (if acc (t.final cols) then contV c₁ (a + 1) (a + 1) G (t.apply cols)
        else contV c₂ (a + 1 + c₁.size) (a + 1 + c₁.size) G (t.apply cols))
    else if pc < a + 1 + c₁.size then contV c₁ (a + 1) pc G cols else contV c₂ (a + 1 + c₁.size) pc G cols
  | loop pre t acc c, a, pc, G, cols =>
    if pc < a + pre.size then
      contV pre a pc (fun x' => if acc (t.final x') then contV c (a + pre.size + 1) (a + pre.size + 1)
        (fun x => ∑' y, (den (loop pre t acc c) x).dist y * G y) (t.apply x') else G (t.apply x')) cols
    else if pc = a + pre.size then
      (if acc (t.final cols) then contV c (a + pre.size + 1) (a + pre.size + 1)
        (fun x => ∑' y, (den (loop pre t acc c) x).dist y * G y) (t.apply cols) else G (t.apply cols))
    else contV c (a + pre.size + 1) pc (fun x => ∑' y, (den (loop pre t acc c) x).dist y * G y) cols

/-- The expected cost until exit plus the expected value of `H` at exit, from `pc`. -/
noncomputable def costV : Code r → ℕ → ℕ → (List (Col r) → ℝ≥0∞) → List (Col r) → ℝ≥0∞
  | op o, _, _, H, cols => (cols.length + 1 : ℝ≥0∞) + H (o.apply cols)
  | rnd o, _, _, H, cols =>
    (cols.length + 2 : ℝ≥0∞) + (2⁻¹ * H ((o false).apply cols) + 2⁻¹ * H ((o true).apply cols))
  | seq c₁ c₂, a, pc, H, cols =>
    if pc < a + c₁.size then costV c₁ a pc (fun x => costV c₂ (a + c₁.size) (a + c₁.size) H x) cols
    else costV c₂ (a + c₁.size) pc H cols
  | ite t acc c₁ c₂, a, pc, H, cols =>
    if pc = a then
      (cols.length + 1 : ℝ≥0∞) + (if acc (t.final cols) then costV c₁ (a + 1) (a + 1) H (t.apply cols)
        else costV c₂ (a + 1 + c₁.size) (a + 1 + c₁.size) H (t.apply cols))
    else if pc < a + 1 + c₁.size then costV c₁ (a + 1) pc H cols else costV c₂ (a + 1 + c₁.size) pc H cols
  | loop pre t acc c, a, pc, H, cols =>
    if pc < a + pre.size then
      costV pre a pc (fun x' => (x'.length + 1 : ℝ≥0∞) + if acc (t.final x') then
        costV c (a + pre.size + 1) (a + pre.size + 1)
          (fun x => (den (loop pre t acc c) x).cost 1 + ∑' y, (den (loop pre t acc c) x).dist y * H y) (t.apply x')
        else H (t.apply x')) cols
    else if pc = a + pre.size then
      (cols.length + 1 : ℝ≥0∞) + if acc (t.final cols) then costV c (a + pre.size + 1) (a + pre.size + 1)
        (fun x => (den (loop pre t acc c) x).cost 1 + ∑' y, (den (loop pre t acc c) x).dist y * H y) (t.apply cols)
        else H (t.apply cols)
    else costV c (a + pre.size + 1) pc
      (fun x => (den (loop pre t acc c) x).cost 1 + ∑' y, (den (loop pre t acc c) x).dist y * H y) cols

end Code

end RM

end RegularSampling
