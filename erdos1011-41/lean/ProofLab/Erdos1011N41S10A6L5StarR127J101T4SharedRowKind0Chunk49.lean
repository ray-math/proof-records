import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row1656 : Erdos1011Row := ⟨[(27, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1657 : Erdos1011Row := ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1659 : Erdos1011Row := ⟨[(57, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1660 : Erdos1011Row := ⟨[(59, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1661 : Erdos1011Row := ⟨[(67, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1662 : Erdos1011Row := ⟨[(69, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1668 : Erdos1011Row := ⟨[(7, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1669 : Erdos1011Row := ⟨[(9, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1672 : Erdos1011Row := ⟨[(27, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1673 : Erdos1011Row := ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1675 : Erdos1011Row := ⟨[(57, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1676 : Erdos1011Row := ⟨[(59, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk49 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row1656,n41SharedS10A6L5StarR127J101T4Kind0Row1657,n41SharedS10A6L5StarR127J101T4Kind0Row1659,n41SharedS10A6L5StarR127J101T4Kind0Row1660,n41SharedS10A6L5StarR127J101T4Kind0Row1661,n41SharedS10A6L5StarR127J101T4Kind0Row1662,n41SharedS10A6L5StarR127J101T4Kind0Row1668,n41SharedS10A6L5StarR127J101T4Kind0Row1669,n41SharedS10A6L5StarR127J101T4Kind0Row1672,n41SharedS10A6L5StarR127J101T4Kind0Row1673,n41SharedS10A6L5StarR127J101T4Kind0Row1675,n41SharedS10A6L5StarR127J101T4Kind0Row1676]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk49_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk49 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [1656, 1657, 1659, 1660, 1661, 1662, 1668, 1669, 1672, 1673, 1675, 1676] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk49_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk49, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk49_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1656_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1656 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk49_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1656_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1657_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1657 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1657_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1659_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1659 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1659_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1660_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1660 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1660_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1661_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1661 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1661_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1662_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1662 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1662_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1668_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1668 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1668_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1669_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1669 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1669_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1672_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1672 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1672_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1673_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1673 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1673_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1675_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1675 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1675_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1676_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1676 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1676_sub
end ProofLab.Erdos1011N41
