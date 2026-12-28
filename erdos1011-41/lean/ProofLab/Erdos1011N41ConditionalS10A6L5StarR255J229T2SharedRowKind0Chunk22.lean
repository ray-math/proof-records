import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row712 : Erdos1011Row := ⟨[(68, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row715 : Erdos1011Row := ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row716 : Erdos1011Row := ⟨[(16, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row718 : Erdos1011Row := ⟨[(35, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row719 : Erdos1011Row := ⟨[(36, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row720 : Erdos1011Row := ⟨[(38, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row725 : Erdos1011Row := ⟨[(45, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row727 : Erdos1011Row := ⟨[(48, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row729 : Erdos1011Row := ⟨[(58, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row730 : Erdos1011Row := ⟨[(68, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row732 : Erdos1011Row := ⟨[(14, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row733 : Erdos1011Row := ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row712,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row715,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row716,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row718,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row719,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row720,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row725,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row727,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row729,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row730,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row732,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row733]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [712, 715, 716, 718, 719, 720, 725, 727, 729, 730, 732, 733] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row712_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row712 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row712_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row715_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row715 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row715_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row716_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row716 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row716_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row718_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row718 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row718_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row719_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row719 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row719_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row720_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row720 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row720_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row725_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row725 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row725_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row727_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row727 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row727_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row729_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row729 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row729_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row730_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row730 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row730_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row732_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row732 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row732_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row733_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row733 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row733_sub
end ProofLab.Erdos1011N41
