# Reconstruction for diagrams with at most two rows

`LeeTwoRows.reconstruct_at_most_two` states the result directly for the unchanged `leeBag`. The theorem covers empty shapes and single rows as well as two positive rows. Both candidates must have at most two rows.

Put these modules beside the files in the adjacent rowmotion-through-ten folder and the registered `Target.lean`. Build that folder first in the pinned environment. Then compile and check each name in REPLAY.txt with `lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` and `leanchecker NAME`.

The known forward model in Eu, Hioe and Lee, arXiv:2605.29431v1, equation 4.12, agrees with our ideal-length update. The linked original proof verifies this directly against the frozen update. The two-row inverse uses the total area, two-element antichain count, empty-orbit length and its size-one coefficient. Credit to Tony Lee for the question and to Eu, Hioe and Lee for prior forward calculations. The derivation and Lean proof were contributed by Codex (GPT-6) and collaborating Codex team members under CC BY 4.0.
