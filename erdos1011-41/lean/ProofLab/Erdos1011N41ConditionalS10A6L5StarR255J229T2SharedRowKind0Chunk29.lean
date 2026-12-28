import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row902 : Erdos1011Row := ⟨[(58, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row903 : Erdos1011Row := ⟨[(78, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row911 : Erdos1011Row := ⟨[(8, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row916 : Erdos1011Row := ⟨[(16, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row917 : Erdos1011Row := ⟨[(17, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row933 : Erdos1011Row := ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row936 : Erdos1011Row := ⟨[(28, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row938 : Erdos1011Row := ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row939 : Erdos1011Row := ⟨[(78, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row941 : Erdos1011Row := ⟨[(36, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row942 : Erdos1011Row := ⟨[(37, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row945 : Erdos1011Row := ⟨[(68, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row902,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row903,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row911,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row916,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row917,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row933,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row936,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row938,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row939,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row941,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row942,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row945]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [902, 903, 911, 916, 917, 933, 936, 938, 939, 941, 942, 945] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row902_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row902 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row902_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row903_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row903 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row903_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row911_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row911 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row911_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row916_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row916 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row916_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row917_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row917 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row917_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row933_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row933 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row933_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row936_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row936 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row936_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row938_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row938 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row938_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row939_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row939 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row939_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row941_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row941 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row941_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row942_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row942 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row942_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row945_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row945 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row945_sub
end ProofLab.Erdos1011N41
