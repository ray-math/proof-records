import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1638 : Erdos1011Row := ⟨[(59, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1639 : Erdos1011Row := ⟨[(67, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1640 : Erdos1011Row := ⟨[(69, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1643 : Erdos1011Row := ⟨[(15, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1644 : Erdos1011Row := ⟨[(16, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1648 : Erdos1011Row := ⟨[(57, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1649 : Erdos1011Row := ⟨[(59, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1650 : Erdos1011Row := ⟨[(67, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1651 : Erdos1011Row := ⟨[(69, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1656 : Erdos1011Row := ⟨[(27, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1657 : Erdos1011Row := ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1659 : Erdos1011Row := ⟨[(57, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk71 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1638,n41SharedS10A6L5StarR127J101T3Kind0Row1639,n41SharedS10A6L5StarR127J101T3Kind0Row1640,n41SharedS10A6L5StarR127J101T3Kind0Row1643,n41SharedS10A6L5StarR127J101T3Kind0Row1644,n41SharedS10A6L5StarR127J101T3Kind0Row1648,n41SharedS10A6L5StarR127J101T3Kind0Row1649,n41SharedS10A6L5StarR127J101T3Kind0Row1650,n41SharedS10A6L5StarR127J101T3Kind0Row1651,n41SharedS10A6L5StarR127J101T3Kind0Row1656,n41SharedS10A6L5StarR127J101T3Kind0Row1657,n41SharedS10A6L5StarR127J101T3Kind0Row1659]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk71_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk71 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1638, 1639, 1640, 1643, 1644, 1648, 1649, 1650, 1651, 1656, 1657, 1659] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk71_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk71, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk71_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1638_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1638 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk71_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1638_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1639_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1639 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1639_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1640_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1640 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1640_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1643_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1643 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1643_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1644_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1644 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1644_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1648_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1648 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1648_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1649_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1649 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1649_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1650_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1650 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1650_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1651_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1651 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1651_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1656_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1656 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1656_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1657_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1657 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1657_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1659_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1659 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1659_sub
end ProofLab.Erdos1011N41
