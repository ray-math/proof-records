import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1714 : Erdos1011Row := ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1717 : Erdos1011Row := ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1719 : Erdos1011Row := ⟨[(8, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1720 : Erdos1011Row := ⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1721 : Erdos1011Row := ⟨[(35, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1725 : Erdos1011Row := ⟨[(59, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1729 : Erdos1011Row := ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1732 : Erdos1011Row := ⟨[(35, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1735 : Erdos1011Row := ⟨[(58, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1736 : Erdos1011Row := ⟨[(59, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1741 : Erdos1011Row := ⟨[(49, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1743 : Erdos1011Row := ⟨[(59, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk66 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1714,n41SharedS10A5L5R253J101T3Kind0Row1717,n41SharedS10A5L5R253J101T3Kind0Row1719,n41SharedS10A5L5R253J101T3Kind0Row1720,n41SharedS10A5L5R253J101T3Kind0Row1721,n41SharedS10A5L5R253J101T3Kind0Row1725,n41SharedS10A5L5R253J101T3Kind0Row1729,n41SharedS10A5L5R253J101T3Kind0Row1732,n41SharedS10A5L5R253J101T3Kind0Row1735,n41SharedS10A5L5R253J101T3Kind0Row1736,n41SharedS10A5L5R253J101T3Kind0Row1741,n41SharedS10A5L5R253J101T3Kind0Row1743]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk66_eq : n41SharedS10A5L5R253J101T3Kind0Chunk66 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1714, 1717, 1719, 1720, 1721, 1725, 1729, 1732, 1735, 1736, 1741, 1743] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk66_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk66, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk66_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1714_sub : n41SharedS10A5L5R253J101T3Kind0Row1714 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk66_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1714_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1717_sub : n41SharedS10A5L5R253J101T3Kind0Row1717 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1717_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1719_sub : n41SharedS10A5L5R253J101T3Kind0Row1719 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1719_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1720_sub : n41SharedS10A5L5R253J101T3Kind0Row1720 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1720_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1721_sub : n41SharedS10A5L5R253J101T3Kind0Row1721 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1721_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1725_sub : n41SharedS10A5L5R253J101T3Kind0Row1725 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1725_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1729_sub : n41SharedS10A5L5R253J101T3Kind0Row1729 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1729_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1732_sub : n41SharedS10A5L5R253J101T3Kind0Row1732 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1732_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1735_sub : n41SharedS10A5L5R253J101T3Kind0Row1735 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1735_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1736_sub : n41SharedS10A5L5R253J101T3Kind0Row1736 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1736_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1741_sub : n41SharedS10A5L5R253J101T3Kind0Row1741 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1741_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1743_sub : n41SharedS10A5L5R253J101T3Kind0Row1743 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1743_sub
end ProofLab.Erdos1011N41
