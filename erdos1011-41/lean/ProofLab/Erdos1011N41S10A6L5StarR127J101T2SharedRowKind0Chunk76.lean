import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1669 : Erdos1011Row := ⟨[(9, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1672 : Erdos1011Row := ⟨[(27, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1673 : Erdos1011Row := ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1675 : Erdos1011Row := ⟨[(57, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1676 : Erdos1011Row := ⟨[(59, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1677 : Erdos1011Row := ⟨[(67, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1678 : Erdos1011Row := ⟨[(69, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1679 : Erdos1011Row := ⟨[(79, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1681 : Erdos1011Row := ⟨[(35, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1682 : Erdos1011Row := ⟨[(36, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1683 : Erdos1011Row := ⟨[(37, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1684 : Erdos1011Row := ⟨[(39, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk76 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1669,n41SharedS10A6L5StarR127J101T2Kind0Row1672,n41SharedS10A6L5StarR127J101T2Kind0Row1673,n41SharedS10A6L5StarR127J101T2Kind0Row1675,n41SharedS10A6L5StarR127J101T2Kind0Row1676,n41SharedS10A6L5StarR127J101T2Kind0Row1677,n41SharedS10A6L5StarR127J101T2Kind0Row1678,n41SharedS10A6L5StarR127J101T2Kind0Row1679,n41SharedS10A6L5StarR127J101T2Kind0Row1681,n41SharedS10A6L5StarR127J101T2Kind0Row1682,n41SharedS10A6L5StarR127J101T2Kind0Row1683,n41SharedS10A6L5StarR127J101T2Kind0Row1684]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk76_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk76 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1669, 1672, 1673, 1675, 1676, 1677, 1678, 1679, 1681, 1682, 1683, 1684] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk76_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk76, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk76_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1669_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1669 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk76_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1669_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1672_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1672 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1672_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1673_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1673 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1673_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1675_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1675 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1675_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1676_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1676 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1676_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1677_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1677 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1677_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1678_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1678 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1678_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1679_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1679 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1679_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1681_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1681 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1681_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1682_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1682 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1682_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1683_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1683 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1683_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1684_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1684 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1684_sub
end ProofLab.Erdos1011N41
