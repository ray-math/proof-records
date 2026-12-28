import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1770 : Erdos1011Row := ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1771 : Erdos1011Row := ⟨[(933, (1 : Int)), (6, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1773 : Erdos1011Row := ⟨[(8, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1774 : Erdos1011Row := ⟨[(9, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1775 : Erdos1011Row := ⟨[(68, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1776 : Erdos1011Row := ⟨[(69, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1779 : Erdos1011Row := ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1780 : Erdos1011Row := ⟨[(18, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1782 : Erdos1011Row := ⟨[(68, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1783 : Erdos1011Row := ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1787 : Erdos1011Row := ⟨[(28, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1788 : Erdos1011Row := ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk68 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1770,n41SharedS10A5L5R253J101T3Kind0Row1771,n41SharedS10A5L5R253J101T3Kind0Row1773,n41SharedS10A5L5R253J101T3Kind0Row1774,n41SharedS10A5L5R253J101T3Kind0Row1775,n41SharedS10A5L5R253J101T3Kind0Row1776,n41SharedS10A5L5R253J101T3Kind0Row1779,n41SharedS10A5L5R253J101T3Kind0Row1780,n41SharedS10A5L5R253J101T3Kind0Row1782,n41SharedS10A5L5R253J101T3Kind0Row1783,n41SharedS10A5L5R253J101T3Kind0Row1787,n41SharedS10A5L5R253J101T3Kind0Row1788]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk68_eq : n41SharedS10A5L5R253J101T3Kind0Chunk68 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1770, 1771, 1773, 1774, 1775, 1776, 1779, 1780, 1782, 1783, 1787, 1788] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk68_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk68, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk68_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1770_sub : n41SharedS10A5L5R253J101T3Kind0Row1770 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk68_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1770_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1771_sub : n41SharedS10A5L5R253J101T3Kind0Row1771 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1771_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1773_sub : n41SharedS10A5L5R253J101T3Kind0Row1773 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1773_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1774_sub : n41SharedS10A5L5R253J101T3Kind0Row1774 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1774_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1775_sub : n41SharedS10A5L5R253J101T3Kind0Row1775 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1775_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1776_sub : n41SharedS10A5L5R253J101T3Kind0Row1776 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1776_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1779_sub : n41SharedS10A5L5R253J101T3Kind0Row1779 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1779_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1780_sub : n41SharedS10A5L5R253J101T3Kind0Row1780 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1780_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1782_sub : n41SharedS10A5L5R253J101T3Kind0Row1782 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1782_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1783_sub : n41SharedS10A5L5R253J101T3Kind0Row1783 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1783_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1787_sub : n41SharedS10A5L5R253J101T3Kind0Row1787 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1787_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1788_sub : n41SharedS10A5L5R253J101T3Kind0Row1788 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1788_sub
end ProofLab.Erdos1011N41
