import Accelerando.Models.Rendezvous

namespace Accelerando

/-- Registers 7..38 already name V0..V31 in the slice. -/
def AArch64.withReturn (s : AArch64.Schedule) (_ : Unit) : AArch64.Schedule :=
  {s with ops := s.ops ++ [{bytes := 4, pipe := .branch, data := [39]}]}

/-- YMM0..15 occupy 3..18. RSP gets its own name. Site zero is distinct
    from every positive back-edge distance in the loop projection. -/
def Zen2.withReturn (ops : List Op) (_ : Unit) : List Op :=
  ops ++ [
    {bytes := 3, pipe := .vector, data := List.range' 3 16, destinations := List.range' 3 16},
    {bytes := 1, pipe := .branch, branchSite := some 0, reads := 1,
      address := [19], destinations := [19]}]

end Accelerando
