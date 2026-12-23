import N18.Radial.ChartLatitudeMeridianWire

namespace N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.Packing.Rope
open ParkPack (Tree)

/-- Preorder encoding of a proposed tree. Every path and every leaf of
the decoded tree still passes through the full certificate checker. -/
def push (token : String) (stack : List Tree) : List Tree :=
  match token.toList, stack with
  | '0' :: xs, rest => .leaf (Wire.leaf (String.ofList xs)) :: rest
  | '1' :: xs, l :: r :: rest =>
    .above ((String.ofList xs).toNat?.getD 0) l r :: rest
  | '2' :: xs, l :: r :: rest =>
    .across ((String.ofList xs).toNat?.getD 0) l r :: rest
  | _, _ => []

def tree (s : String) : Tree :=
  match (s.splitOn "!").foldr push [] with
  | [u] => u
  | _ => .leaf []

end N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.Packing.Rope
