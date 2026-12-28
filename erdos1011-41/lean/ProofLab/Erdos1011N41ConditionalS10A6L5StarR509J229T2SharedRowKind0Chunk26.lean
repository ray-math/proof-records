import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row903 : Erdos1011Row := ⟨[(78, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row906 : Erdos1011Row := ⟨[(68, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row907 : Erdos1011Row := ⟨[(78, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row911 : Erdos1011Row := ⟨[(8, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row913 : Erdos1011Row := ⟨[(68, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row914 : Erdos1011Row := ⟨[(78, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row925 : Erdos1011Row := ⟨[(28, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row927 : Erdos1011Row := ⟨[(68, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row928 : Erdos1011Row := ⟨[(78, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row933 : Erdos1011Row := ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row936 : Erdos1011Row := ⟨[(28, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row938 : Erdos1011Row := ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row903,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row906,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row907,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row911,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row913,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row914,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row925,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row927,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row928,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row933,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row936,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row938]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [903, 906, 907, 911, 913, 914, 925, 927, 928, 933, 936, 938] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row903_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row903 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row903_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row906_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row906 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row906_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row907_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row907 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row907_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row911_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row911 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row911_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row913_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row913 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row913_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row914_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row914 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row914_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row925_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row925 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row925_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row927_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row927 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row927_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row928_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row928 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row928_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row933_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row933 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row933_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row936_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row936 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row936_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row938_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row938 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row938_sub
end ProofLab.Erdos1011N41
