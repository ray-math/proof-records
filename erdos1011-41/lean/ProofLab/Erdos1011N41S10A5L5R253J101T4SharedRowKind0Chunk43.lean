import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row1616 : Erdos1011Row := ⟨[(868, (1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1617 : Erdos1011Row := ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1618 : Erdos1011Row := ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1619 : Erdos1011Row := ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1620 : Erdos1011Row := ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1621 : Erdos1011Row := ⟨[(89, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1626 : Erdos1011Row := ⟨[(872, (1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1627 : Erdos1011Row := ⟨[(28, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1628 : Erdos1011Row := ⟨[(29, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1632 : Erdos1011Row := ⟨[(8, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1633 : Erdos1011Row := ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1634 : Erdos1011Row := ⟨[(28, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk43 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row1616,n41SharedS10A5L5R253J101T4Kind0Row1617,n41SharedS10A5L5R253J101T4Kind0Row1618,n41SharedS10A5L5R253J101T4Kind0Row1619,n41SharedS10A5L5R253J101T4Kind0Row1620,n41SharedS10A5L5R253J101T4Kind0Row1621,n41SharedS10A5L5R253J101T4Kind0Row1626,n41SharedS10A5L5R253J101T4Kind0Row1627,n41SharedS10A5L5R253J101T4Kind0Row1628,n41SharedS10A5L5R253J101T4Kind0Row1632,n41SharedS10A5L5R253J101T4Kind0Row1633,n41SharedS10A5L5R253J101T4Kind0Row1634]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk43_eq : n41SharedS10A5L5R253J101T4Kind0Chunk43 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [1616, 1617, 1618, 1619, 1620, 1621, 1626, 1627, 1628, 1632, 1633, 1634] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk43_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk43, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk43_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row1616_sub : n41SharedS10A5L5R253J101T4Kind0Row1616 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk43_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1616_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1617_sub : n41SharedS10A5L5R253J101T4Kind0Row1617 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1617_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1618_sub : n41SharedS10A5L5R253J101T4Kind0Row1618 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1618_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1619_sub : n41SharedS10A5L5R253J101T4Kind0Row1619 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1619_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1620_sub : n41SharedS10A5L5R253J101T4Kind0Row1620 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1620_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1621_sub : n41SharedS10A5L5R253J101T4Kind0Row1621 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1621_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1626_sub : n41SharedS10A5L5R253J101T4Kind0Row1626 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1626_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1627_sub : n41SharedS10A5L5R253J101T4Kind0Row1627 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1627_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1628_sub : n41SharedS10A5L5R253J101T4Kind0Row1628 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1628_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1632_sub : n41SharedS10A5L5R253J101T4Kind0Row1632 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1632_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1633_sub : n41SharedS10A5L5R253J101T4Kind0Row1633 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1633_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1634_sub : n41SharedS10A5L5R253J101T4Kind0Row1634 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1634_sub
end ProofLab.Erdos1011N41
