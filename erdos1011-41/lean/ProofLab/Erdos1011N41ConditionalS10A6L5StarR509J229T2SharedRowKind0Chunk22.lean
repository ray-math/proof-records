import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row798 : Erdos1011Row := ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row801 : Erdos1011Row := ⟨[(48, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row802 : Erdos1011Row := ⟨[(78, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row806 : Erdos1011Row := ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row807 : Erdos1011Row := ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row808 : Erdos1011Row := ⟨[(48, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row809 : Erdos1011Row := ⟨[(78, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row812 : Erdos1011Row := ⟨[(58, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row813 : Erdos1011Row := ⟨[(78, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row817 : Erdos1011Row := ⟨[(8, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row819 : Erdos1011Row := ⟨[(58, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row820 : Erdos1011Row := ⟨[(78, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row798,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row801,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row802,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row806,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row807,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row808,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row809,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row812,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row813,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row817,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row819,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row820]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [798, 801, 802, 806, 807, 808, 809, 812, 813, 817, 819, 820] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row798_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row798 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row798_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row801_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row801 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row801_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row802_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row802 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row802_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row806_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row806 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row806_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row807_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row807 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row807_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row808_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row808 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row808_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row809_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row809 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row809_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row812_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row812 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row812_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row813_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row813 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row813_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row817_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row817 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row817_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row819_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row819 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row819_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row820_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row820 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row820_sub
end ProofLab.Erdos1011N41
