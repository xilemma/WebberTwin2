module

import WebberTwin2.Section2
public meta import WebberTwin2.Section1
public meta import WebberTwin2.Section2.Nearest
public meta import WebberTwin2.Section2.Progressions

/-! Executable illustrations; the corresponding facts are proved in the section files. -/

open Weber

#eval (List.range 20).filter (fun m => decide (twinRank m))
#eval (List.range 20).filter (fun m => decide (nonRank m))
#eval ([5, 7, 11, 13, 23] : List ℕ).map (fun p => (p, nearestSixth p))
#eval (List.range 4).map (fun n => (nonRankPlus (n + 1) 5, nonRankMinus (n + 1) 5))
#eval (nonRankPlus 2 5, nonRankMinus 1 13) -- (11, 11): larger-prime overlap
#eval (35, 35 + 2, nearestSixth 35, decide (twinRank (nearestSixth 35)))
