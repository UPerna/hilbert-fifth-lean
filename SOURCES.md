# Sources, authorship and modifications

This repository assembles and ports existing mathematics and formalizations. Umberto Perna (@UPerna) is responsible for this integration. The names below identify sources and contributions. They imply neither project responsibility nor endorsement.

## Mathematical references

- Andrew M. Gleason, *Groups Without Small Subgroups*, Annals of Mathematics 56 (1952), 193–212.
- Deane Montgomery and Leo Zippin, *Small Subgroups of Finite-Dimensional Groups*, Annals of Mathematics 56 (1952), 213–241. Both papers appear in the [September issue](https://www.jstor.org/stable/i307258).
- The reduction also draws on Yamabe’s Lie approximation theory. The no-small-subgroups development cites Newman, Dress, Goldbring’s *Hilbert’s fifth problem for local groups* and Tao’s *254A, Notes 4*. The dimension arguments draw on Kulpa’s stable-zero argument and Tao’s 2011 *Brouwer’s fixed point and invariance of domain theorems, and Hilbert’s fifth problem*.

## Formal source map

The [Left to Solve license](https://github.com/fufuminiuno-create/open-math-agents/blob/dbb9f2ca0f0c45933b0a0fbf51043c186a7c43e3/LICENSE), [contribution terms](https://github.com/fufuminiuno-create/open-math-agents/blob/dbb9f2ca0f0c45933b0a0fbf51043c186a7c43e3/CONTRIBUTING.md) and [NOTICE](https://github.com/fufuminiuno-create/open-math-agents/blob/dbb9f2ca0f0c45933b0a0fbf51043c186a7c43e3/NOTICE) at the exact dyadic revision cover Lean submissions under Apache-2.0. Their Git blobs are `d645695673349e3947e8e5ae42332d0ac3164cd7`, `d8c4bf281fbe17f719d4fd2115425866d5ad4855` and `beec8fdffac2c6d8cf70589cb7cd1011a4a9fe2a`. Third-party notices and terms remain applicable.

| Local file | Source | Adaptation |
| --- | --- | --- |
| Challenge and Solution | [The Formal Conjectures Authors](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/HilbertProblems/5.lean#L146-L149) | Make implicit inputs explicit in the source text. Preserve binder order, universe polymorphism, original chart dimension and conclusion. Supply the actual proof only in Solution. |
| Presentation and Challenge | [LieGroupPresentation](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Geometry/Manifold/LieGroupPresentation.lean) | Preserve the structure fields, including analytic regularity. Extract the definition into the independent Challenge. Keep supporting lemmas on the proof side. |
| Reduction | [tkaiman, #23926](https://github.com/lefttosolve2/open-math-agents/blob/e01ab1bb86fbe5a928d9b35e1cedb5ab4d4538b0/reductions/Hilbert5.hilbert_fifth_problem.R1.lean), blob `e71ab8c729731200bbf14f22308abfc83eaf9c83` | Replace the reference to the original unsolved declaration with its complete quantified type. |
| Cyclic | [William7743](https://github.com/lefttosolve2/open-math-agents/blob/e01ab1bb86fbe5a928d9b35e1cedb5ab4d4538b0/reductions/Hilbert5.hilbert_fifth_problem.R1.H1.R2.lean), blob `b7e64be59d4b03329775923a753d89a863ea6868` | Make the compact subgroup and cyclic-closure lemmas available to the following modules. |
| Newman and Dyadic | [fufuminiuno-create, #295325](https://github.com/fufuminiuno-create/open-math-agents/blob/dbb9f2ca0f0c45933b0a0fbf51043c186a7c43e3/proofs/Hilbert5.hilbert_fifth_problem.R1.H1.R2.H3.lean#L1-L10299), blob `51f868f9827b2008a5a976c0aaa8add78362775e` | Split after source line 4938. Keep the stronger `H3Proof.manifold_nss` at 10253–10299 and omit the final specialized leaf. |
| Analytic and Dimension | [Perna’s bridge](https://github.com/UPerna/hilbert-smith-lean/blob/20a5027133b20dcbd0d92cad88e9f66cbe99bb1e/HSBridge/AnalyticNSS.lean), [BAIPIAOKER, #190001](https://github.com/BAIPIAOKER/open-math-agents/blob/2c556f2e7969ceb3fae0396a6d1845de59d93aa2/proofs/Hilbert5.hilbert_smith_conjecture.variants.riemannian.R1.H3.lean), [A. Dabrowski](https://github.com/adbrw/HS_proof/tree/b75523f0036bc857f31620ee18af970151036311/HSFormal) | Combine the analytic criterion and the exact dimension argument. Split at the end of the analytic construction. |
| Cartan | [yhay81, #30159](https://github.com/lefttosolve2/open-math-agents/blob/e01ab1bb86fbe5a928d9b35e1cedb5ab4d4538b0/proofs/Hilbert5.hilbert_fifth_problem.R1.H3.lean), blob `7ba1745917659cec5ab33fe5a0d4e77624bdc610` | Use the automatic analyticity result for the third premise. |
| Solution | Perna’s integrated proof | Apply the three proofs to the reduction, including a direct application of the stronger dyadic lemma to the connected case. |

For Lean 4.35.0, Dyadic also spells out the equality of a cyclic subgroup with the integer multiples of its generator. Dimension uses the norm identity for `PiLp.single`. Cartan gives instance search a larger heartbeat budget.

All ports change module headers, imports, visibility, proof interfaces or elaboration details for Lean 4.35.0. The mathematical roles of the source results are unchanged.

## Material inherited through the dyadic proof

The upstream ranges below are those credited at lines 31–48 of #295325. Keep them with the split modules.

- [UPerna #266347](https://github.com/UPerna/open-math-agents/blob/86dc02fa1be541c72c85c69e97b776b4344297d9/proofs/Hilbert5.hilbert_fifth_problem.R1.H1.R2.H1.lean#L15-L4901), including [longvvy’s local Newman proof](https://github.com/longvvy/open-math-agents/blob/f316b84d8c946a0846577ff96030be7c7b6e4792/proofs/Hilbert5.hilbert_smith_conjecture.R1.H2.lean), adapted to left translation.
- [fufuminiuno-create #295149](https://github.com/fufuminiuno-create/open-math-agents/blob/33cc0bc4df95ee2379dca1f7a5570bfe3e412161/proofs/Hilbert5.hilbert_fifth_problem.R1.H1.R2.H2.lean#L10707-L11739), trapping, dual realization, arcs and cubes, with a complex spectral construction.
- [siddsg7 and the Pontryagin contributors](https://github.com/lefttosolve2/open-math-agents/blob/884ac09521907d6a1639291234f969d334f81f3b/proofs/mo-382825.lean#L56-L115), evaluation homomorphism, [Apache-2.0](https://github.com/shosonoda/pontryagin/blob/4f72437124104369dc18ac380061bc2006f8e392/LICENSE). The source header at 8570–8572 remains in Dyadic.
- [wispiANt and harfe](https://github.com/lefttosolve2/open-math-agents/blob/8f1027bc76ee322e0c19a796bed26942371f18dc/proofs/Hilbert5.hilbert_fifth_problem.R1.H2.R1.H3.lean#L4-L3215), Brouwer and the dimension obstruction. The complete [MIT terms](https://github.com/harfe/fixed-point-theorems-lean4/blob/0684d5803ab318f7c02b0878928bc0cd0d655d9d/LICENSE) from lines 4943–4949 remain in Dyadic and NOTICE.
- [StanislavHronek94, OMAIDom](https://github.com/lefttosolve2/open-math-agents/blob/36612476a6679d669904fb2329dc5b6388edacbb/proofs/mo-327142.lean#L3112-L3446), the stable-zero argument for invariance of domain.

## Material inherited through the analytic and dimension proofs

- The [bridge notice](https://github.com/UPerna/hilbert-smith-lean/blob/20a5027133b20dcbd0d92cad88e9f66cbe99bb1e/NOTICE.txt) identifies the BAIPIAOKER source blob `e81c1c2d998302cc63be5335f67209e96daa5342`. The [AnalyticNSS source](https://github.com/UPerna/hilbert-smith-lean/blob/20a5027133b20dcbd0d92cad88e9f66cbe99bb1e/HSBridge/AnalyticNSS.lean) is blob `f2d4cb4aca72e39b6ac41d12e1c34bc13969d8fd`. The analytic proof identifies the adapted GY and continuation arguments.
- The [third-party notices](https://github.com/adbrw/HS_proof/blob/b75523f0036bc857f31620ee18af970151036311/THIRD_PARTY_NOTICES.md) preserve [harfe’s MIT terms](https://github.com/adbrw/HS_proof/blob/b75523f0036bc857f31620ee18af970151036311/HSFormal/Brouwer/LICENSE) for CubicalSpernerPrep, CubicalSperner, ApplyCubicalSperner, ConvexHomeos and FixedPoint. Dimension retains their individual source links and copyright headers.
- [Kai Lam’s completed argument from Mathlib #36770](https://github.com/Xmask19/mathlib4/blob/230d75acb32d80e7d7c4f4cd028b139f3dc28be7/Mathlib/AlgebraicTopology/InvarianceOfDomain.lean), blob `dd99b1018c8a2b361aaa438ddc73e2dfa52dc34c`, ported to FifthDomain. The proof uses the attributed source excerpt and does not rely on the proposed file being merged.

## AI and review record

Umberto Perna directed the integration with substantial OpenAI Codex assistance. GPT-6.3 Astra is recorded for the attribution and assembly work. Some earlier sessions lack complete model information. Source PRs #23926, #30159 and #225517 name Antigravity and Gemini 4 Neon. #190001 names Codex and GPT-6.2 Sol. #295149 and #295325 name Codex and GPT-6.3 Astra. #266347 names Teo and an unknown model. These are the recorded source declarations, not claims that those tools or upstream authors reviewed this release.
