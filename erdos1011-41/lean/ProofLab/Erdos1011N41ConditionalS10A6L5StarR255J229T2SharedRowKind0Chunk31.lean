import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row965 : Erdos1011Row := ⟨[(38, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row968 : Erdos1011Row := ⟨[(78, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row970 : Erdos1011Row := ⟨[(46, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row971 : Erdos1011Row := ⟨[(47, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row972 : Erdos1011Row := ⟨[(48, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row975 : Erdos1011Row := ⟨[(78, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row977 : Erdos1011Row := ⟨[(14, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row978 : Erdos1011Row := ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row979 : Erdos1011Row := ⟨[(17, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row981 : Erdos1011Row := ⟨[(46, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row982 : Erdos1011Row := ⟨[(47, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row983 : Erdos1011Row := ⟨[(48, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row965,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row968,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row970,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row971,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row972,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row975,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row977,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row978,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row979,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row981,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row982,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row983]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [965, 968, 970, 971, 972, 975, 977, 978, 979, 981, 982, 983] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row965_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row965 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row965_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row968_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row968 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row968_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row970_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row970 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row970_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row971_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row971 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row971_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row972_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row972 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row972_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row975_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row975 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row975_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row977_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row977 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row977_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row978_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row978 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row978_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row979_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row979 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row979_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row981_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row981 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row981_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row982_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row982 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row982_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row983_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row983 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row983_sub
end ProofLab.Erdos1011N41
