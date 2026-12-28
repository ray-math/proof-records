import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row1639 : Erdos1011Row := ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1640 : Erdos1011Row := ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1642 : Erdos1011Row := ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1643 : Erdos1011Row := ⟨[(8, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1644 : Erdos1011Row := ⟨[(9, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1655 : Erdos1011Row := ⟨[(884, (1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1656 : Erdos1011Row := ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1657 : Erdos1011Row := ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1658 : Erdos1011Row := ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1660 : Erdos1011Row := ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1662 : Erdos1011Row := ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1663 : Erdos1011Row := ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk73 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row1639,n41SharedS10A5L5R127J101T3Kind0Row1640,n41SharedS10A5L5R127J101T3Kind0Row1642,n41SharedS10A5L5R127J101T3Kind0Row1643,n41SharedS10A5L5R127J101T3Kind0Row1644,n41SharedS10A5L5R127J101T3Kind0Row1655,n41SharedS10A5L5R127J101T3Kind0Row1656,n41SharedS10A5L5R127J101T3Kind0Row1657,n41SharedS10A5L5R127J101T3Kind0Row1658,n41SharedS10A5L5R127J101T3Kind0Row1660,n41SharedS10A5L5R127J101T3Kind0Row1662,n41SharedS10A5L5R127J101T3Kind0Row1663]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk73_eq : n41SharedS10A5L5R127J101T3Kind0Chunk73 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [1639, 1640, 1642, 1643, 1644, 1655, 1656, 1657, 1658, 1660, 1662, 1663] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk73_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk73, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk73_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row1639_sub : n41SharedS10A5L5R127J101T3Kind0Row1639 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk73_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1639_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1640_sub : n41SharedS10A5L5R127J101T3Kind0Row1640 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1640_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1642_sub : n41SharedS10A5L5R127J101T3Kind0Row1642 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1642_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1643_sub : n41SharedS10A5L5R127J101T3Kind0Row1643 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1643_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1644_sub : n41SharedS10A5L5R127J101T3Kind0Row1644 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1644_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1655_sub : n41SharedS10A5L5R127J101T3Kind0Row1655 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1655_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1656_sub : n41SharedS10A5L5R127J101T3Kind0Row1656 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1656_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1657_sub : n41SharedS10A5L5R127J101T3Kind0Row1657 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1657_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1658_sub : n41SharedS10A5L5R127J101T3Kind0Row1658 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1658_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1660_sub : n41SharedS10A5L5R127J101T3Kind0Row1660 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1660_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1662_sub : n41SharedS10A5L5R127J101T3Kind0Row1662 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1662_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1663_sub : n41SharedS10A5L5R127J101T3Kind0Row1663 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1663_sub
end ProofLab.Erdos1011N41
