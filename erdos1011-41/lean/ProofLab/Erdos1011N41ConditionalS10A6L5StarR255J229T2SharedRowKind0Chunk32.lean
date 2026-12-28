import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row986 : Erdos1011Row := ⟨[(78, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row991 : Erdos1011Row := ⟨[(28, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row992 : Erdos1011Row := ⟨[(46, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row993 : Erdos1011Row := ⟨[(47, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row994 : Erdos1011Row := ⟨[(48, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row996 : Erdos1011Row := ⟨[(68, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1009 : Erdos1011Row := ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1012 : Erdos1011Row := ⟨[(58, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1014 : Erdos1011Row := ⟨[(68, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1015 : Erdos1011Row := ⟨[(78, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1018 : Erdos1011Row := ⟨[(16, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1019 : Erdos1011Row := ⟨[(17, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row986,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row991,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row992,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row993,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row994,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row996,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1009,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1012,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1014,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1015,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1018,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1019]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [986, 991, 992, 993, 994, 996, 1009, 1012, 1014, 1015, 1018, 1019] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row986_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row986 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row986_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row991_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row991 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row991_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row992_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row992 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row992_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row993_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row993 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row993_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row994_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row994 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row994_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row996_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row996 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row996_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1009_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1009 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1009_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1012_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1012 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1012_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1014_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1014 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1014_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1015_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1015 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1015_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1018_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1018 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1018_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1019_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1019 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1019_sub
end ProofLab.Erdos1011N41
