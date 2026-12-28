import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part24 : List Erdos1011Row := [⟨[(1161, (-1 : Int)), (1197, (-1 : Int)), (1289, (-1 : Int)), (1641, (-1 : Int)), (1653, (-1 : Int)), (1657, (-1 : Int)), (1673, (-1 : Int)), (1701, (-1 : Int)), (1705, (-1 : Int)), (1709, (-1 : Int)), (1717, (-1 : Int)), (1721, (-1 : Int)), (1769, (-1 : Int)), (1781, (-1 : Int)), (1785, (-1 : Int)), (1801, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (48, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (68, (-1 : Int)), (79, (-1 : Int)), (233, (1 : Int)), (245, (1 : Int)), (249, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part24_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part24, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part24,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 1, 2, 1, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part24_sub
end ProofLab.Erdos1011N41
