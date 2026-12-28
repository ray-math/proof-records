import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row1693 : Erdos1011Row := ⟨[(28, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1694 : Erdos1011Row := ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1695 : Erdos1011Row := ⟨[(58, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1696 : Erdos1011Row := ⟨[(59, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1701 : Erdos1011Row := ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1702 : Erdos1011Row := ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1704 : Erdos1011Row := ⟨[(28, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1705 : Erdos1011Row := ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1706 : Erdos1011Row := ⟨[(58, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1707 : Erdos1011Row := ⟨[(59, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1710 : Erdos1011Row := ⟨[(35, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1714 : Erdos1011Row := ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk47 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row1693,n41SharedS10A5L5R127J101T5Kind0Row1694,n41SharedS10A5L5R127J101T5Kind0Row1695,n41SharedS10A5L5R127J101T5Kind0Row1696,n41SharedS10A5L5R127J101T5Kind0Row1701,n41SharedS10A5L5R127J101T5Kind0Row1702,n41SharedS10A5L5R127J101T5Kind0Row1704,n41SharedS10A5L5R127J101T5Kind0Row1705,n41SharedS10A5L5R127J101T5Kind0Row1706,n41SharedS10A5L5R127J101T5Kind0Row1707,n41SharedS10A5L5R127J101T5Kind0Row1710,n41SharedS10A5L5R127J101T5Kind0Row1714]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk47_eq : n41SharedS10A5L5R127J101T5Kind0Chunk47 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [1693, 1694, 1695, 1696, 1701, 1702, 1704, 1705, 1706, 1707, 1710, 1714] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk47_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk47, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk47_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row1693_sub : n41SharedS10A5L5R127J101T5Kind0Row1693 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk47_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1693_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1694_sub : n41SharedS10A5L5R127J101T5Kind0Row1694 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1694_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1695_sub : n41SharedS10A5L5R127J101T5Kind0Row1695 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1695_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1696_sub : n41SharedS10A5L5R127J101T5Kind0Row1696 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1696_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1701_sub : n41SharedS10A5L5R127J101T5Kind0Row1701 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1701_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1702_sub : n41SharedS10A5L5R127J101T5Kind0Row1702 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1702_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1704_sub : n41SharedS10A5L5R127J101T5Kind0Row1704 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1704_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1705_sub : n41SharedS10A5L5R127J101T5Kind0Row1705 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1705_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1706_sub : n41SharedS10A5L5R127J101T5Kind0Row1706 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1706_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1707_sub : n41SharedS10A5L5R127J101T5Kind0Row1707 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1707_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1710_sub : n41SharedS10A5L5R127J101T5Kind0Row1710 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1710_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1714_sub : n41SharedS10A5L5R127J101T5Kind0Row1714 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1714_sub
end ProofLab.Erdos1011N41
