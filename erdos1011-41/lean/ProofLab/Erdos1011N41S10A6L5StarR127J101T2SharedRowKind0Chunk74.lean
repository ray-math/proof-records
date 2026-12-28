import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1630 : Erdos1011Row := ⟨[(79, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1631 : Erdos1011Row := ⟨[(837, (1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (9, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (69, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1634 : Erdos1011Row := ⟨[(7, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1635 : Erdos1011Row := ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1637 : Erdos1011Row := ⟨[(57, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1638 : Erdos1011Row := ⟨[(59, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1639 : Erdos1011Row := ⟨[(67, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1640 : Erdos1011Row := ⟨[(69, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1641 : Erdos1011Row := ⟨[(79, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1643 : Erdos1011Row := ⟨[(15, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1644 : Erdos1011Row := ⟨[(16, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1648 : Erdos1011Row := ⟨[(57, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk74 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1630,n41SharedS10A6L5StarR127J101T2Kind0Row1631,n41SharedS10A6L5StarR127J101T2Kind0Row1634,n41SharedS10A6L5StarR127J101T2Kind0Row1635,n41SharedS10A6L5StarR127J101T2Kind0Row1637,n41SharedS10A6L5StarR127J101T2Kind0Row1638,n41SharedS10A6L5StarR127J101T2Kind0Row1639,n41SharedS10A6L5StarR127J101T2Kind0Row1640,n41SharedS10A6L5StarR127J101T2Kind0Row1641,n41SharedS10A6L5StarR127J101T2Kind0Row1643,n41SharedS10A6L5StarR127J101T2Kind0Row1644,n41SharedS10A6L5StarR127J101T2Kind0Row1648]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk74_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk74 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1630, 1631, 1634, 1635, 1637, 1638, 1639, 1640, 1641, 1643, 1644, 1648] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk74_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk74, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk74_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1630_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1630 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk74_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1630_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1631_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1631 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1631_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1634_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1634 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1634_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1635_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1635 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1635_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1637_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1637 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1637_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1638_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1638 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1638_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1639_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1639 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1639_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1640_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1640 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1640_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1641_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1641 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1641_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1643_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1643 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1643_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1644_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1644 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1644_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1648_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1648 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1648_sub
end ProofLab.Erdos1011N41
