import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1862 : Erdos1011Row := ⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1863 : Erdos1011Row := ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1864 : Erdos1011Row := ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1867 : Erdos1011Row := ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1869 : Erdos1011Row := ⟨[(8, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1870 : Erdos1011Row := ⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1871 : Erdos1011Row := ⟨[(35, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1872 : Erdos1011Row := ⟨[(38, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1873 : Erdos1011Row := ⟨[(39, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1875 : Erdos1011Row := ⟨[(59, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1879 : Erdos1011Row := ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1882 : Erdos1011Row := ⟨[(35, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1862,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1863,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1864,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1867,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1869,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1870,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1871,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1872,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1873,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1875,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1879,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1882]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1862, 1863, 1864, 1867, 1869, 1870, 1871, 1872, 1873, 1875, 1879, 1882] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1862_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1862 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1862_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1863_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1863 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1863_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1864_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1864 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1864_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1867_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1867 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1867_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1869_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1869 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1869_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1870_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1870 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1870_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1871_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1871 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1871_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1872_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1872 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1872_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1873_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1873 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1873_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1875_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1875 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1875_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1879_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1879 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1879_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1882_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1882 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1882_sub
end ProofLab.Erdos1011N41
