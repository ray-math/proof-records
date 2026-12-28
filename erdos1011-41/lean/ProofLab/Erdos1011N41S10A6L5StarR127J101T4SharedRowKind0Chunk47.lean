import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row1596 : Erdos1011Row := ⟨[(46, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1599 : Erdos1011Row := ⟨[(67, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1600 : Erdos1011Row := ⟨[(69, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1603 : Erdos1011Row := ⟨[(14, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1604 : Erdos1011Row := ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1607 : Erdos1011Row := ⟨[(46, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1611 : Erdos1011Row := ⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1616 : Erdos1011Row := ⟨[(27, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1617 : Erdos1011Row := ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1622 : Erdos1011Row := ⟨[(69, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1626 : Erdos1011Row := ⟨[(57, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1627 : Erdos1011Row := ⟨[(59, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk47 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row1596,n41SharedS10A6L5StarR127J101T4Kind0Row1599,n41SharedS10A6L5StarR127J101T4Kind0Row1600,n41SharedS10A6L5StarR127J101T4Kind0Row1603,n41SharedS10A6L5StarR127J101T4Kind0Row1604,n41SharedS10A6L5StarR127J101T4Kind0Row1607,n41SharedS10A6L5StarR127J101T4Kind0Row1611,n41SharedS10A6L5StarR127J101T4Kind0Row1616,n41SharedS10A6L5StarR127J101T4Kind0Row1617,n41SharedS10A6L5StarR127J101T4Kind0Row1622,n41SharedS10A6L5StarR127J101T4Kind0Row1626,n41SharedS10A6L5StarR127J101T4Kind0Row1627]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk47_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk47 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [1596, 1599, 1600, 1603, 1604, 1607, 1611, 1616, 1617, 1622, 1626, 1627] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk47_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk47, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk47_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1596_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1596 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk47_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1596_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1599_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1599 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1599_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1600_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1600 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1600_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1603_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1603 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1603_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1604_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1604 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1604_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1607_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1607 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1607_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1611_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1611 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1611_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1616_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1616 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1616_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1617_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1617 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1617_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1622_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1622 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1622_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1626_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1626 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1626_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1627_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1627 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1627_sub
end ProofLab.Erdos1011N41
