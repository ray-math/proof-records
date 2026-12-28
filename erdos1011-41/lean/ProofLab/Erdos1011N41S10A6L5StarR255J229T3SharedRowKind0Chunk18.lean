import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row642 : Erdos1011Row := ⟨[(46, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row644 : Erdos1011Row := ⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row646 : Erdos1011Row := ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row647 : Erdos1011Row := ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row649 : Erdos1011Row := ⟨[(46, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row651 : Erdos1011Row := ⟨[(68, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row655 : Erdos1011Row := ⟨[(28, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row656 : Erdos1011Row := ⟨[(46, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row658 : Erdos1011Row := ⟨[(68, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row666 : Erdos1011Row := ⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row669 : Erdos1011Row := ⟨[(68, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row671 : Erdos1011Row := ⟨[(15, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk18 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row642,n41SharedS10A6L5StarR255J229T3Kind0Row644,n41SharedS10A6L5StarR255J229T3Kind0Row646,n41SharedS10A6L5StarR255J229T3Kind0Row647,n41SharedS10A6L5StarR255J229T3Kind0Row649,n41SharedS10A6L5StarR255J229T3Kind0Row651,n41SharedS10A6L5StarR255J229T3Kind0Row655,n41SharedS10A6L5StarR255J229T3Kind0Row656,n41SharedS10A6L5StarR255J229T3Kind0Row658,n41SharedS10A6L5StarR255J229T3Kind0Row666,n41SharedS10A6L5StarR255J229T3Kind0Row669,n41SharedS10A6L5StarR255J229T3Kind0Row671]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk18_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk18 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [642, 644, 646, 647, 649, 651, 655, 656, 658, 666, 669, 671] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk18_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk18, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk18_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row642_sub : n41SharedS10A6L5StarR255J229T3Kind0Row642 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk18_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row642_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row644_sub : n41SharedS10A6L5StarR255J229T3Kind0Row644 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row644_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row646_sub : n41SharedS10A6L5StarR255J229T3Kind0Row646 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row646_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row647_sub : n41SharedS10A6L5StarR255J229T3Kind0Row647 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row647_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row649_sub : n41SharedS10A6L5StarR255J229T3Kind0Row649 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row649_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row651_sub : n41SharedS10A6L5StarR255J229T3Kind0Row651 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row651_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row655_sub : n41SharedS10A6L5StarR255J229T3Kind0Row655 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row655_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row656_sub : n41SharedS10A6L5StarR255J229T3Kind0Row656 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row656_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row658_sub : n41SharedS10A6L5StarR255J229T3Kind0Row658 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row658_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row666_sub : n41SharedS10A6L5StarR255J229T3Kind0Row666 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row666_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row669_sub : n41SharedS10A6L5StarR255J229T3Kind0Row669 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row669_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row671_sub : n41SharedS10A6L5StarR255J229T3Kind0Row671 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row671_sub
end ProofLab.Erdos1011N41
