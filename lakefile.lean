import Lake
open Lake DSL

package jarPart3

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

require jarPart1 from git "https://github.com/XenoAmess/jar13-lean-part1" @ "461882f8f1ee64a0130372ba9325d3ee588d85b7"

require jarPart2 from git "https://github.com/XenoAmess/jar13-lean-part2" @ "89ff899665c194b2f244c61ad83b03efc4a186e0"

@[default_target]
lean_lib JarProof3 where
  srcDir := "proof"
  roots := ((include_str "modules.txt").splitOn "\n" |>.filter (· != "") |>.map Lean.Name.mkSimple).toArray
  moreLeanArgs := #["-j1", "--tstack=65536"]
