import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row1664 : Erdos1011Row := ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1669 : Erdos1011Row := ⟨[(29, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1671 : Erdos1011Row := ⟨[(49, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1673 : Erdos1011Row := ⟨[(900, (1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1674 : Erdos1011Row := ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1675 : Erdos1011Row := ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1676 : Erdos1011Row := ⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1679 : Erdos1011Row := ⟨[(8, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1680 : Erdos1011Row := ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1682 : Erdos1011Row := ⟨[(59, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1685 : Erdos1011Row := ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1689 : Erdos1011Row := ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk46 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row1664,n41SharedS10A5L5R127J101T5Kind0Row1669,n41SharedS10A5L5R127J101T5Kind0Row1671,n41SharedS10A5L5R127J101T5Kind0Row1673,n41SharedS10A5L5R127J101T5Kind0Row1674,n41SharedS10A5L5R127J101T5Kind0Row1675,n41SharedS10A5L5R127J101T5Kind0Row1676,n41SharedS10A5L5R127J101T5Kind0Row1679,n41SharedS10A5L5R127J101T5Kind0Row1680,n41SharedS10A5L5R127J101T5Kind0Row1682,n41SharedS10A5L5R127J101T5Kind0Row1685,n41SharedS10A5L5R127J101T5Kind0Row1689]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk46_eq : n41SharedS10A5L5R127J101T5Kind0Chunk46 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [1664, 1669, 1671, 1673, 1674, 1675, 1676, 1679, 1680, 1682, 1685, 1689] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk46_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk46, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk46_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row1664_sub : n41SharedS10A5L5R127J101T5Kind0Row1664 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk46_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1664_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1669_sub : n41SharedS10A5L5R127J101T5Kind0Row1669 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1669_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1671_sub : n41SharedS10A5L5R127J101T5Kind0Row1671 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1671_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1673_sub : n41SharedS10A5L5R127J101T5Kind0Row1673 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1673_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1674_sub : n41SharedS10A5L5R127J101T5Kind0Row1674 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1674_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1675_sub : n41SharedS10A5L5R127J101T5Kind0Row1675 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1675_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1676_sub : n41SharedS10A5L5R127J101T5Kind0Row1676 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1676_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1679_sub : n41SharedS10A5L5R127J101T5Kind0Row1679 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1679_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1680_sub : n41SharedS10A5L5R127J101T5Kind0Row1680 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1680_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1682_sub : n41SharedS10A5L5R127J101T5Kind0Row1682 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1682_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1685_sub : n41SharedS10A5L5R127J101T5Kind0Row1685 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1685_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1689_sub : n41SharedS10A5L5R127J101T5Kind0Row1689 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1689_sub
end ProofLab.Erdos1011N41
