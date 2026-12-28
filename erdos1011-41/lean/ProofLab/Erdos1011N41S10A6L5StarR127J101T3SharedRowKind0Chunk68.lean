import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1574 : Erdos1011Row := ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1576 : Erdos1011Row := ⟨[(7, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1577 : Erdos1011Row := ⟨[(9, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1578 : Erdos1011Row := ⟨[(36, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1581 : Erdos1011Row := ⟨[(67, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1582 : Erdos1011Row := ⟨[(69, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1586 : Erdos1011Row := ⟨[(16, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1589 : Erdos1011Row := ⟨[(36, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1592 : Erdos1011Row := ⟨[(67, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1593 : Erdos1011Row := ⟨[(69, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1596 : Erdos1011Row := ⟨[(46, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1597 : Erdos1011Row := ⟨[(47, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk68 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1574,n41SharedS10A6L5StarR127J101T3Kind0Row1576,n41SharedS10A6L5StarR127J101T3Kind0Row1577,n41SharedS10A6L5StarR127J101T3Kind0Row1578,n41SharedS10A6L5StarR127J101T3Kind0Row1581,n41SharedS10A6L5StarR127J101T3Kind0Row1582,n41SharedS10A6L5StarR127J101T3Kind0Row1586,n41SharedS10A6L5StarR127J101T3Kind0Row1589,n41SharedS10A6L5StarR127J101T3Kind0Row1592,n41SharedS10A6L5StarR127J101T3Kind0Row1593,n41SharedS10A6L5StarR127J101T3Kind0Row1596,n41SharedS10A6L5StarR127J101T3Kind0Row1597]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk68_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk68 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1574, 1576, 1577, 1578, 1581, 1582, 1586, 1589, 1592, 1593, 1596, 1597] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk68_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk68, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk68_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1574_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1574 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk68_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1574_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1576_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1576 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1576_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1577_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1577 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1577_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1578_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1578 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1578_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1581_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1581 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1581_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1582_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1582 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1582_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1586_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1586 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1586_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1589_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1589 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1589_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1592_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1592 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1592_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1593_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1593 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1593_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1596_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1596 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1596_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1597_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1597 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1597_sub
end ProofLab.Erdos1011N41
