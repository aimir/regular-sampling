# Writing style guide (excerpt)

Recovered from the transcript of the Erdős 1162 paper-writing session. The
full guide is `publication/WRITING_STYLE.md` on the author's laptop (865
lines). Only these parts appear in the transcript so far:

- lines 176–445: "Overall structure" (end of Section III) and Section IV,
  "Exposition and the flow of an argument";
- Section V, "Terminology", and Section VII, "Theorems, proofs, and
  statements";
- two lines from Section VI, "Notation".

Missing: I (The voice), II (The reader and the stance), III (Abstract,
Introduction), most of VI (Notation), VIII (Citations and literature),
IX (Paragraphs and sentences), X (Punctuation and typography), XI, XII
(Checklist before sending a draft).

Quotes in italics are the author's comments on drafts of the Erdős 1162
paper. The examples refer to that paper.

---

## III. The architecture of a paper (end)

- **(hard) Explain the strategy rather than display computations.** *"The paper
  structure is all wrong, with way too much focus on technical computation and
  no explanation of methodology or strategy at all. Crucial computations should
  be in the appendix, dense technical work could be omitted from the paper
  altogether."*
- Order the proof so that the reader carries one goal at a time. Put the
  tools a proof needs before the statement, and the proof right after the
  statement and its discussion: *"Why doesn't this come after the section
  that states theorem 3.6 then????"* / *"What are you doing here and why. I
  thought we'd start proving Theorem 3.6 next."* Announce each limitation
  where it arises, so that the next step is motivated, rather than circling
  back to it later: *"we start by describing how a universal bound would
  solve everything, then pivot to something that seems completely unrelated
  and unmotivated, and finally circle back"* (18 December 2026).
- As a general pattern, not a hard rule: explain what you are going to do, do
  it, then summarize what you did. The author likes this at every level: the
  paper, each section and subsection, and each theorem, proposition, or lemma
  (7 December 2026). Its purpose is *"to keep the reader aware of what we're
  doing and why"*. Skip it when the reader already has the context, for example
  right after an explanation, or after a proof short enough to remember.
  Before a long stretch of case analysis, say exactly what each part will
  show and how it feeds the main result: *"It's important that we set the
  right expectations here since this is the last time we have global context
  before delving into a lot of details"* (18 December 2026).
- No table of contents: *"Remove. It's a paper, not a book."* References come
  before the appendix.
- An overview is a bird's-eye view. It has no new lemmas or theorems, no
  notation that is not needed later, and no definitions restated with "Let
  ...": *"Saying 'choose the constant so it works' is not a lemma."*
- A large topic gets its own section: *"I think this merits being a whole
  section at this point."* A result goes in the section whose tools it uses.
- Break a dense subsection into named paragraphs (`\paragraph{Title.}`), so
  that the reader can follow the narrative step by step (decided 3 December
  2026). The titles are short, plain, and use only terms the text defines, for
  example "Counting by one orbit.", "The cost of an orbit.", and "From the
  heuristic to a proof."
- Headings must match their content: *"Looks like the only thing we prove here
  is not about the main term."* Material goes under the heading it belongs to:
  *"This should be part of the next subsection - it is neither a convention nor
  notation."*
- Split a corollary into separate ones when its parts have independent proofs.
- Formal verification takes two or three sentences and a link. Hypotheses,
  versions, and differences from the paper belong in the repository: *"Those
  differences should be details of the Lean repo, while keeping this paper
  clean."* One sentence says that the repository contains the programs and
  instructions to reproduce the data.
- A computational supplement holds only finite checks, each stated without
  proof and pointing to the code that proves it. General mathematics belongs in
  the paper: *"It's kind of a cop out to have real maths in the supplement and
  not just finite checks."* Every PDF will be reviewed as part of the work.
- When readers will ask "why not do it the other way?", answer in a short
  paragraph in the text.
- **(hard) No proof may lean on a later section.** *"No, this is not defined
  yet, and might feel circular even if it isn't. Either find a self-contained
  argument (you don't really need full saddle-point here) or fully move the
  saddle-point calculations here."* Look for an elementary argument first (in
  Section 2, an average over the orbit actions replaced the saddle point).
- An overview paragraph that opens a section uses no notation that the section
  has not introduced yet: *"remove the 'D', no sense in touching on this
  notation here before it's been introduced. Adds nothing"* (5 December 2026).

---

## IV. Exposition and the flow of an argument

**Order**
- **Top down.** Say what you are about to prove before the details: *"Are you
  explaining or proving? If it's the second, state what you prove before
  delving into the details."* Also: *"Maybe if I knew what we were trying to do
  it'd help too."*
- **(hard) Motivation comes before the calculation it motivates.** *"If you
  choose to have it motivated it should be before the calculation instead of
  after it."* Explain why a quantity matters before introducing the tool that
  computes it. For example: fix the objects, set up the bound with $\sigma$ left
  as a number of subdirect products, explain why it must be small, and only
  then bring in Goursat's lemma. The same holds for each step inside a proof:
  say how the step helps before carrying it out. This keeps coming back, most
  recently in a proof that counted hyperplanes without saying why: *"You're
  explaining everything but the part that needs explaining - why do you count
  hyperplanes?"* / *"Why do we care about those? The statement of the Lemma is
  about full subspaces."* Again on 18 December 2026, at an unexplained
  choice of a parameter in a proof: *"What's going on here. Non of this is
  motivated in any way"*, and at a factor used before its role was
  explained: *"Wat / Where did this come from"*. Say what a choice achieves
  before making it ("the last term is smallest when $x$ is close to $y$, so
  we choose ...").
- Put conventions at the start of their scope: *"This sentence interrupts the
  flow and should be moved to the beginning of the subsection."*
- Place a cited question right before the result that answers it: *"If you
  wanna reference the RDT question's phrasing you should state it right before
  the Corollary statement."*

**What to leave out**
- **(hard) Every sentence must convey something specific:** *"What is this
  sentence meant to convey?"* / *"Literally meaningless"* ("They are governed by
  the squares of their elements") / *"what is this saying?"* Delete a true sentence if it breaks the flow: *"Just remove this
  sentence, breaks the flow."* Say a simple fact in one plain sentence:
  *"That's a lot of words to just say that it lies in some hyperplane of V.
  Just say that!"*
- **(hard) Don't state the obvious.** *"Obviously. Delete this part."* /
  *"Yeah, obviously. No need to say it, delete."* / *"Obvious, can be removed."*
  Don't justify standard facts: *"readers can be assumed to be familiar enough
  with binomial formulae."* / *"Are you sure we even need that level of
  detail? We could just assert that one exists?"* (a faithful irreducible
  representation of $D_8$). Don't verify an easy comparison or write out
  the middle step of a chain of estimates: *"I think it's enough to just say
  length 4 is the worst case."* / *"No need for this middle step"* / *"Just
  say that the sum is therefore at most b_n (7/8)^{m/2} I don't understand
  why all this fluff is needed lol"* (12 December 2026). Bound a series by
  the standard argument in one sentence, such as a small ratio of
  consecutive summands. Once you have named a standard notion, don't gloss
  it: "$V_4$ acts regularly" needs no "that is, on itself by translation",
  and "the subgroup $A_3$ of $\Sym(O)$" needs no "that is, the $3$-cycles on
  $O$ that fix every point outside $O$" (12 December 2026). Leave routine
  conventions implicit, such as identifying $S_{n-k}\times S_k$ with a
  subgroup of $S_n$, or using one constant $c$ for two theorems: *"This is
  kinda obvious, might be better left implicit"* / *"I wouldn't even mention
  it TBH"* (14 December 2026).
- Don't list what you do not assume or do not do: *"Why is this here? Do you
  wanna just tell a bunch of other stuff you don't assume??"*
- Include a condition only if it is needed: *"Why is that needed? If it isn't
  let's not mention it here."* State the property actually used, not a weaker
  one: *"I really do need it to be exponentially close to 1, just bounded is
  not enough and not important."*
- **(hard) Don't repeat.** *"No need to repeat yourselves."* / *"Remove, no need
  to say that 100 times."* / *"Why define it twice?"* / *"Absolutely no need to
  list them twice."* Avoid near-duplicate claims: *"How is that different from
  the 'almost all are critical' before?"* If the argument is repeated anyway,
  drop the pointer to where it was first explained: *"Remove this prefix if
  you're just gonna repeat the whole argument again. Doesn't add anything"*
  ("As explained in Section 1.3", 17 December 2026).
- Don't raise a topic nobody asked about: *"Who said anything about nilpotency
  classes?"* If you raise one, answer the obvious follow-up: *"If not, what's
  its nilpotency class?"*
- **(hard) Prefer the concrete tool to an abstraction you don't need:** *"Why
  even introduce modules into this is beyond me."* / *"Can we only talk about
  the case of F_2 instead of working in full generality for no reason?"* / *"seems
  like a huge overkill ... These are 2 very specific groups, just choose a \rho
  for each"* (a general existence proof of a faithful representation). Prefer plain words to cute
  notation: "a fixed point", not "$S_1$".
- Tables must add information: *"The table doesn't add any data."* Remove
  material that adds nothing and discourages: *"It provides no real addition
  and is also just kinda sad."*

**What to put in**
- Don't leave apparent omissions. If you treat even $k$, say what happens for
  odd $k$: *"Well, what happens when it isn't?"* / *"We should at least mention
  it so it doesn't come across as an omission."* A statement that holds in all
  cases goes where it isn't tied to one case.
- Motivate the choice of what you discuss: *"Why are you telling me about them?
  Are they especially easy? Especially hard?"* If nothing depends on it, cut it.
  Explain a threshold before the text relies on it: *"Why is this the
  threshold we care about? The previous subsection should say something about
  it near the end"* (14 December 2026).
- When you use a result proved later, say how it is proved, in one clause:
  *"Which is proven how?"*
- When a computation is done by machine or by hand, say so: "a finite
  calculation shows that ...". Justify a count that isn't obvious: *"Can you
  explain why?"*
- Make a structure explicit when you refer to its parts: *"Maybe write it
  explicitly as a direct sum of the F^{k_i}s, otherwise the 'ith summand' thing doesn't really
  make sense."*

**Helping the reader keep track**
- Recall earlier items by their content, not their label: *"No one remembers
  what (1.1) is at this point. Say 'the existing bounds on s_n by Roney-Dougal
  and Tracey'."* Also: *"Remind in a couple of words what it is. No need to
  restate the whole thing."* The same holds forward: don't name a result by
  its number before it is stated. *"No point in naming a theorem before it
  was introduced (unless it has an indicative name)"*: write "we describe how
  to turn ... into ...", not "we prove Theorem 4.1, which turns ..." (17
  December 2026). The same holds for "the theorem" and "the following
  theorem": *"What theorem? Did you discuss it before? If not, it doesn't
  need to be introduced as if it were a member of the nobility"*, and
  "Sections 4–7 prove the following theorem" goes after the statement:
  *"Say it after the Theorem is stated"* (18 December 2026).
- When an object comes back, say again where it comes from: *"Remind the reader
  why this matters - where does s_r^* come from?"*
- When a section uses something defined far back, repeat it in full rather
  than point to it: *"repeat it in full here"* (a product formula), *"what's
  g_a? ... repeat the definition here"*, *"kernels of what map? Remind the
  reader, as table 1 is far above this page and they won't go back to it
  now"*, and *"Recall that b_n = n! c_m is precisely the number of ways to
  ..."*. This holds even a page later, if the definition sat inside a
  paragraph: *"What are those a? Are they defined somewhere?"* (14 December
  2026, the ratios $a_j=s_j/s_j^*$). Recall it before the display that
  uses it, not in a trailing "where ... as in Section 3.1": *"If you
  revisit/remind me of something, do it before you actually use it"* (18
  December 2026). Before a proof that is far from its
  theorem, restate the theorem briefly: *"restate/shortly remind the reader
  above what Theorem 1.1 is"*.
- Give the range of every index of a sum: *"what range of j"*.
- Name what a symbol counts when it reappears in a new role: *", where t is the
  total number of D_8 and 2^{1+4}_+ factors. (right?)"*
- Carry every error term through to the end, so the reader sees it absorbed:
  *"also carry the 1+O(m 2^{-m/2}) factor from before so it's clear we didn't
  forget it, it just gets swallowed by the 1+O(2^{-m/16})"*.
- Prove that a map defined on a quotient is well defined: *"why is this well
  defined? (i.e., independent of the choice of representative x)"*.
- Build a structure from its parts: define a map on each factor first, then
  combine the coordinates. *"This is much clearer to me though, once we do that
  we can move to writing stuff additively."*
- When a proof is hard to follow, slow down: give a small example and spell
  out each correspondence. The author stopped reading at *"ok I'm really lost"*
  and *"wat"* (an annihilator in a dual space). Prefer a direct object (the
  subgroup $M=G\cap\Phi(D)$) to its dual. If the author gets lost at the same
  place again, look for a simpler argument instead of rewording the old one.
- State a standing assumption as an assumption: *"say explicitly that you
  assume n to be even for now"*, and write "Assume first that $n=2m$ is even"
  rather than "let $n=2m$ be even". Don't announce a reduction the text does
  not carry out: *"not really...?"*.
- Avoid vague back-references. Replace "above", "this", or "the count above"
  with the thing itself unless it is immediately above: *"If it's not right
  above this it's better to state what count instead of saying 'above'."* /
  *"To what? To the method? To the choice of an orbit?"*
- Attach the letter to the noun to tie it to earlier text: "an action $K$", "an
  orbit $O$": *"write the letter to connect it mentally to the previous
  subsection for the reader."*
- Don't name-drop a section without context: *"don't just name-drop Section 3
  without context."*

**Precision of claims**
- A claim must be what is shown: *"That doesn't show what you claim it shows,
  only a lower bound."* / *"Well that's not precise right? You need a bound on
  the rest of the Js too."*
- State exhaustiveness and quantifiers explicitly: *"Together they cover all
  possible U (say that)."* / *"Is that for all such q? If so you should say
  that."* / *"At most? Or exactly?"* / *"Is that a fixed orbit or some orbit? Do
  we count those with at least 1 orbit on which the action is U or are they
  counted with multiplicity? Very unclear."*
- If some cases need separate treatment, say so where the split is made:
  *"please say it explicitly that those J will need to be treated separately."*
- Don't create an apparent contradiction with an earlier section: *"The last
  section just said showed a bound with delta=1/4... Does it not work for all
  non-critical actions?"*
- Don't weaken a result for no reason: *"m/16 should be enough, shouldn't it?"*

**Case analyses, heuristics, and informal notions**
- Write a case analysis as if/elif/else, with the default first and the
  exceptions named: *"Perhaps it'd be easier to move this default clause to the
  start of item 1 seeing as it's the default, and cite ... as the exceptions."*
  A list of classes is a numbered list.
- Label a heuristic as a heuristic. Don't let structural words miscount: a
  closing "Finally," made the author read *"So it sounds like three
  things..."*. Use the induction hypothesis instead of a heuristic when it is
  available: *"Can't we assume that to be the case by induction?"*
- **(hard) One informal notion, one meaning.** When an informal word such as
  "cost" or "wasted" carries an argument, define it once and use it in one
  sense only: *"I think we're freely mixing different things here and it's very
  confusing to the reader."*
- Informal analogies must be accurate: *"Not every orbit on 2d_2(U) points would
  contribute this many dimensions."* / *"'gives back' and 'removes'... measure
  different things."* Don't state something and then take it back: *"It does,
  it's just that it can't be avoided... it adds nothing but confuses the
  reader."*
- An example must show one clear thing, and it must be an example of the claim
  it illustrates: *"The example is still unclear - what is it trying to show?"*
  / *"The example does nothing to explain this."* Drop the parts of an example that confuse more than
  they help.

**Parameters**
- No mystery placeholders: *"Then why not just write a bound instead of this
  mystery K?"* Quantify every new constant: *"What's lambda? If there's some
  lambda>0 such that..."* If a parameter can be absorbed into another, absorb
  it.

---


## V. Terminology

- **(hard) No invented terms.** *"That's not a thing. BULLSHIT MADE UP TERM
  WITHOUT EXPLANATION."* / *"Meaningless term you made up."* / *"You keep making
  words up as if they mean anything."* Terms rejected so far: carry, glue,
  section bound, sections of permutation modules, transfer estimate, transfer
  theorem, seam, owner, consumer, carrier, marker, sector, loss, lift (without a
  definition), packet, "typical" (undefined), and "formalizable" (it clashes
  with formal verification).
- Check for clashes with standard meanings: *"sections of modules are some sheaf
  theoretic thing AFAIK."* / *"In my head Z is pretty reserved for the
  center."*
- Use standard terms exactly. A subdirect product is a subdirect product *of
  groups* $K_1,\ldots,K_\ell$ (or of $H$ and $K$), never of their product:
  *"Not a subdirect product of D but rather a subdirect product of K_1, K_2,
  ..."* / *"Again, no such thing as a subdirect product of a group."*
- Don't introduce a well-known term as if it were new ("we call such a
  subgroup ..."). Use it as the existing term it is: *"something like
  'therefore, these are precisely the subdirect products...'"*.
- If you are not sure a term is standard, define it in plain words where it
  first appears: *"Are those standard terms? I'm honestly not sure."* For
  example, "regular" and "natural" became "acts regularly" and "acts on the four
  vertices of a square". Attach a standard name with "also known as": "also
  known as the Galois numbers". When a standard term exists, use it, as with
  "labeled subgroups".
- No "the" before a term introduced for the first time: *"No 'the' if this is
  the first time we introduce them."* No "the" before a generic plural:
  "Transitive $2$-groups need the most care."
- Choose the formal word over the colloquial one (*"Use a more formal-sounding
  word here"*), and the plain word over jargon.
- Keep "orbit" and "action" apart: *"What does it mean for an orbit to be a
  2-group? Did you mean an action?"* Use one word per concept and one concept
  per word: *"Let's keep the terminology precise and unambiguous."*
- Phrase a counting statement as a counting statement: *"It sounds like a small
  error in the subgroup, which doesn't mean anything. If it's an enumeration
  claim, phrase it as such."*

Replacements the author has asked for:

| Drafted | Preferred |
|---|---|
| close to | asymptotically close to |
| determined by | uniquely determined by |
| can be put on $k$ points | can be realized on $k$ points |
| a subspace *is* a subgroup | a subspace corresponds to a subgroup |
| holds for the critical actions | holds precisely for the four critical actions described above |
| contributes about $2^{x}$ | contributes at most about $2^{x}$ (say which direction) |
| measures how fast it grows when points are added | ... shrinks when points are removed (get the direction right) |
| collects notation | introduces notation |
| this is a recurrence | this provides a recursive bound |
| it does not | this is not the case |
| quotients other than ... | quotients that are not ... |
| each of these orbits costs | each of these orbits would have cost (counterfactual) |
| and this is why | which is why |
| As a consequence, (several follow) | Consequences |
| the main part of the paper (for the remainder) | the rest of the paper |
| an upper bound (paired with a lower one) | a matching upper bound |
| uses only | only uses |
| bound the noncritical subgroups | bound the number of noncritical subgroups |
| up to a factor $1+\mathcal{O}(\cdot)$ | up to a multiplicative $1+\mathcal{O}(\cdot)$ factor |
| all but $\mathcal{O}(2^{-cn}s_n)$ of the subgroups | all but an $\mathcal{O}(2^{-cn})$ fraction of the subgroups |
| all but $\mathcal{O}(2^{(1/16-c)n^2})$ subgroups | all but an $\mathcal{O}(2^{-cn^2})$ fraction of the subgroups (*"Cleaner that way"*) |
| with quotient a $2$-group | with a $2$-group quotient |
| so that $\sigma(H,K)$ is the number of | which is also the number of |
| the first six values of $s_n$ are | the sequence $s_n$ starts |
| the case analyses | the detailed case analyses behind Sections 6–8: ... (say of what) |
| Additionally, we show | We show (to connect to the previous sentence) |
| Consider first | We start by considering |
| Such groups are rare | Fortunately, such groups are rare |
| If ... (a justification) | Indeed, if ... |
| So the ... (concluding a step) | Therefore, the ... |

---

## VI. Notation (two lines only)

- Uppercase letters denote groups and lowercase letters numbers. Constants
  $c$, $C$ and generating functions may stay uppercase.
- (line 821, Appendix A) Numbers are lowercase.
- (from the round-27 log) The lowercase rule includes auxiliary numbers:
  $M_j$ became $u_j$.

## VII. Theorems, proofs, and statements

- Theorem statements are italic (the default plain theorem style). The author
  asked for upright on 30 October and reversed it on 31 October: *"I'm sorry,
  theorem statements should keep being italicized."*
- Say "we prove" before a theorem. Never drop a theorem into the text without
  prose around it.
- Don't call bookkeeping a lemma.
- Keep a statement clean, and put remarks right after it: *"This doesn't belong
  here but as a following sentence right after the Corollary statement."* A
  short definition the statement needs goes inside it: *"This sentence should
  be part of the corollary's statement."* But a statement must not introduce
  a batch of new objects. Define them, with their motivation, in the text
  before it, and let the statement only quantify and list conditions:
  *"Whatttt / This is way too much new definitions to cram into the statement
  of a Theorem"* (18 December 2026, triples $(C_i,d_i,v_i)$ defined inside a
  theorem).
- Don't add unnecessary hypotheses: *"Why does it have to be finite?"*
- In a proof, say "for large enough $n$" when it is needed, and name the
  constants. In an overview, "sufficiently large" is enough: *"Just say 'large
  enough'."*
- When one statement changes, update every statement that depends on it:
  *"Should be modified accordingly."* Check cross-references: *"Don't you mean
  Theorems 1.1 and 1.3 together imply Theorem 1.2?"*
- Cite a standard lemma where it is used: *"Source? Should have some citation
  here"* (Goursat's lemma). Don't reprove results from the literature: *"No need
  to prove all the pre-existing theorems in what you write."*

---


## Additions after round 27 (from the session's summary, paraphrased)

- Each subsection opens with how it serves the proof promised so far.
  Introduce a general object where it is needed, and say why it is needed:
  *"Why work with general G_n?"*
- *"Quoting the future is not helpful."*
- Motivate each condition of a statement before the statement, and split
  the simple case from the general one: *"That's too much context without
  motivation for me to carry in my head."*
- A new name must say why it fits: *"What does it have to do with
  recurrence? Unclear."*
- Give the size of every margin: *"Of what size? Constant? If yes say so."*
- Lowercase letters for numbers, including auxiliary ones.
