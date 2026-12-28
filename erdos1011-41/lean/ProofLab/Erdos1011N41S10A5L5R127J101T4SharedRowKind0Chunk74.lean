import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row1681 : Erdos1011Row := ⟨[(58, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1682 : Erdos1011Row := ⟨[(59, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1685 : Erdos1011Row := ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1688 : Erdos1011Row := ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1689 : Erdos1011Row := ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1693 : Erdos1011Row := ⟨[(28, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1694 : Erdos1011Row := ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1695 : Erdos1011Row := ⟨[(58, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1696 : Erdos1011Row := ⟨[(59, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1701 : Erdos1011Row := ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1702 : Erdos1011Row := ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1704 : Erdos1011Row := ⟨[(28, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk74 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row1681,n41SharedS10A5L5R127J101T4Kind0Row1682,n41SharedS10A5L5R127J101T4Kind0Row1685,n41SharedS10A5L5R127J101T4Kind0Row1688,n41SharedS10A5L5R127J101T4Kind0Row1689,n41SharedS10A5L5R127J101T4Kind0Row1693,n41SharedS10A5L5R127J101T4Kind0Row1694,n41SharedS10A5L5R127J101T4Kind0Row1695,n41SharedS10A5L5R127J101T4Kind0Row1696,n41SharedS10A5L5R127J101T4Kind0Row1701,n41SharedS10A5L5R127J101T4Kind0Row1702,n41SharedS10A5L5R127J101T4Kind0Row1704]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk74_eq : n41SharedS10A5L5R127J101T4Kind0Chunk74 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [1681, 1682, 1685, 1688, 1689, 1693, 1694, 1695, 1696, 1701, 1702, 1704] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk74_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk74, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk74_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row1681_sub : n41SharedS10A5L5R127J101T4Kind0Row1681 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk74_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1681_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1682_sub : n41SharedS10A5L5R127J101T4Kind0Row1682 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1682_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1685_sub : n41SharedS10A5L5R127J101T4Kind0Row1685 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1685_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1688_sub : n41SharedS10A5L5R127J101T4Kind0Row1688 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1688_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1689_sub : n41SharedS10A5L5R127J101T4Kind0Row1689 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1689_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1693_sub : n41SharedS10A5L5R127J101T4Kind0Row1693 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1693_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1694_sub : n41SharedS10A5L5R127J101T4Kind0Row1694 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1694_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1695_sub : n41SharedS10A5L5R127J101T4Kind0Row1695 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1695_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1696_sub : n41SharedS10A5L5R127J101T4Kind0Row1696 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1696_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1701_sub : n41SharedS10A5L5R127J101T4Kind0Row1701 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1701_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1702_sub : n41SharedS10A5L5R127J101T4Kind0Row1702 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1702_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1704_sub : n41SharedS10A5L5R127J101T4Kind0Row1704 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1704_sub
end ProofLab.Erdos1011N41
