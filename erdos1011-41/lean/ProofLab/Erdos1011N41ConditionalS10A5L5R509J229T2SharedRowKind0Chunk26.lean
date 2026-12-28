import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row836 : Erdos1011Row := ⟨[(58, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row837 : Erdos1011Row := ⟨[(78, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row841 : Erdos1011Row := ⟨[(28, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row843 : Erdos1011Row := ⟨[(58, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row844 : Erdos1011Row := ⟨[(78, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row849 : Erdos1011Row := ⟨[(8, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row852 : Erdos1011Row := ⟨[(28, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row854 : Erdos1011Row := ⟨[(58, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row855 : Erdos1011Row := ⟨[(78, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row856 : Erdos1011Row := ⟨[(524, (1 : Int)), (35, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row857 : Erdos1011Row := ⟨[(35, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row858 : Erdos1011Row := ⟨[(37, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row836,n41SharedConditionalS10A5L5R509J229T2Kind0Row837,n41SharedConditionalS10A5L5R509J229T2Kind0Row841,n41SharedConditionalS10A5L5R509J229T2Kind0Row843,n41SharedConditionalS10A5L5R509J229T2Kind0Row844,n41SharedConditionalS10A5L5R509J229T2Kind0Row849,n41SharedConditionalS10A5L5R509J229T2Kind0Row852,n41SharedConditionalS10A5L5R509J229T2Kind0Row854,n41SharedConditionalS10A5L5R509J229T2Kind0Row855,n41SharedConditionalS10A5L5R509J229T2Kind0Row856,n41SharedConditionalS10A5L5R509J229T2Kind0Row857,n41SharedConditionalS10A5L5R509J229T2Kind0Row858]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [836, 837, 841, 843, 844, 849, 852, 854, 855, 856, 857, 858] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row836_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row836 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row836_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row837_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row837 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row837_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row841_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row841 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row841_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row843_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row843 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row843_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row844_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row844 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row844_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row849_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row849 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row849_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row852_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row852 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row852_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row854_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row854 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row854_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row855_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row855 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row855_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row856_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row856 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row856_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row857_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row857 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row857_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row858_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row858 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row858_sub
end ProofLab.Erdos1011N41
