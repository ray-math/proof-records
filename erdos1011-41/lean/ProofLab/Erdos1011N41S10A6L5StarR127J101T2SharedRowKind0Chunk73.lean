import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1611 : Erdos1011Row := ⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1616 : Erdos1011Row := ⟨[(27, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1617 : Erdos1011Row := ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1618 : Erdos1011Row := ⟨[(46, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1619 : Erdos1011Row := ⟨[(47, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1620 : Erdos1011Row := ⟨[(49, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1621 : Erdos1011Row := ⟨[(67, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1622 : Erdos1011Row := ⟨[(69, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1626 : Erdos1011Row := ⟨[(57, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1627 : Erdos1011Row := ⟨[(59, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1628 : Erdos1011Row := ⟨[(67, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1629 : Erdos1011Row := ⟨[(69, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk73 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1611,n41SharedS10A6L5StarR127J101T2Kind0Row1616,n41SharedS10A6L5StarR127J101T2Kind0Row1617,n41SharedS10A6L5StarR127J101T2Kind0Row1618,n41SharedS10A6L5StarR127J101T2Kind0Row1619,n41SharedS10A6L5StarR127J101T2Kind0Row1620,n41SharedS10A6L5StarR127J101T2Kind0Row1621,n41SharedS10A6L5StarR127J101T2Kind0Row1622,n41SharedS10A6L5StarR127J101T2Kind0Row1626,n41SharedS10A6L5StarR127J101T2Kind0Row1627,n41SharedS10A6L5StarR127J101T2Kind0Row1628,n41SharedS10A6L5StarR127J101T2Kind0Row1629]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk73_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk73 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1611, 1616, 1617, 1618, 1619, 1620, 1621, 1622, 1626, 1627, 1628, 1629] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk73_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk73, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk73_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1611_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1611 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk73_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1611_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1616_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1616 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1616_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1617_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1617 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1617_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1618_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1618 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1618_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1619_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1619 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1619_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1620_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1620 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1620_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1621_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1621 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1621_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1622_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1622 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1622_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1626_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1626 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1626_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1627_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1627 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1627_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1628_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1628 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1628_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1629_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1629 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1629_sub
end ProofLab.Erdos1011N41
