/-
  M5, layer F1: the coin machine of a register-machine program, and its Turing-machine bound. Its transition map is
  the concatenation of the two passes of `RM/Trans.lean`, so CSLib's transducer and concatenation combinators give a
  multi-tape machine computing it in linear time and no work space.
-/
import RegularSampling.Machine.RM.Trans

namespace RegularSampling

namespace RM

open Cslib.Automata Turing

variable {r P : ℕ}

/-- The coin machine of a program: pass 1 (header) followed by pass 2 (columns). -/
def Prog.machine (p : Prog r P) : CoinMachine := ⟨fun s => (passT p false).eval s ++ (passT p true).eval s⟩

/-- The encoding of the result of a register-machine step. -/
def encOut : Cfg r P ⊕ List Bool → List Bool
  | .inl c => c.enc
  | .inr o => true :: o

theorem machine_step_enc (p : Prog r P) (b : Bool) (c : Cfg r P) :
    p.machine.step (b :: c.enc) = encOut (p.stepRM c b) := by
  simp only [Prog.machine, pass_enc, Prog.stepRM]
  unfold runOut
  cases p.code c.pc <;> simp [encOut, Cfg.enc]

theorem machine_step_raw (p : Prog r P) (b : Bool) (x : List Bool) (hx : marker (b :: false :: x) = false) :
    p.machine.step (b :: false :: x) = (initCfg x : Cfg r P).enc := by
  simp only [Prog.machine, pass_raw p _ b x hx]
  simp [initCfg, Cfg.enc]

theorem marker_inputCode (b : Bool) (n d : ℕ) : marker (b :: false :: inputCode n d) = false := by
  unfold marker inputCode
  rcases n with _ | n
  · rcases d with _ | d <;> simp [List.replicate_succ]
  · simp [List.replicate_succ]

theorem halted_enc (c : Cfg r P) : halted c.enc = false := rfl

/-- **The Turing-machine bound**: the transition map of `p.machine` is computable in linear time and no space. -/
theorem machine_computable (p : Prog r P) : ∃ C : ℕ,
    MultiTapeTM.ComputableInTimeAndSpaceOfLength p.machine.step encBits encBits (fun ℓ => C * ℓ + C)
      (fun _ => 0) := by
  have h0 := MultiTapeTM.computableInTimeAndSpace_id (α := Bits) (enc := encBits)
  obtain ⟨m₁, hm₁⟩ := (passT p false).exists_outputBoundedBy_of_finite
  obtain ⟨m₂, hm₂⟩ := (passT p true).exists_outputBoundedBy_of_finite
  have h1 := MultiTapeTM.ComputableInTimeAndSpace.transduceOutput (f' := (passT p false).eval)
    (encOut' := encBits) (passT p false) (m := m₁) (l := m₁) (fun q b => hm₁ q (some b)) (fun q => hm₁ q none)
    (fun a => rfl) h0
  have h2 := MultiTapeTM.ComputableInTimeAndSpace.transduceOutput (f' := (passT p true).eval)
    (encOut' := encBits) (passT p true) (m := m₂) (l := m₂) (fun q b => hm₂ q (some b)) (fun q => hm₂ q none)
    (fun a => rfl) h0
  have h3 := MultiTapeTM.ComputableInTimeAndSpace.concatenate (f := p.machine.step) (encOut := encBits) h1 h2
    (fun x => rfl)
  set M := max 1 m₁ + max 1 m₂ + m₁ + m₂ + 2
  refine ⟨6 * M + 2, h3.mono (fun a => ?_) (fun a => by simp)⟩
  have e1 : max 1 m₁ ≤ M := by omega
  have e2 : max 1 m₂ ≤ M := by omega
  have e3 : m₁ ≤ M := by omega
  have e4 : m₂ ≤ M := by omega
  set ℓ := (encBits a).length
  have f1 : max 1 m₁ * (ℓ + 1) ≤ M * (ℓ + 1) := Nat.mul_le_mul_right _ e1
  have f2 : max 1 m₂ * (ℓ + 1) ≤ M * (ℓ + 1) := Nat.mul_le_mul_right _ e2
  have f3 : M * ℓ ≤ M * ℓ := le_rfl
  nlinarith

end RM

end RegularSampling
