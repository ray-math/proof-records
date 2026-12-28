import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row956 : Erdos1011Row := ⟨[(68, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row957 : Erdos1011Row := ⟨[(78, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row960 : Erdos1011Row := ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row961 : Erdos1011Row := ⟨[(17, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row963 : Erdos1011Row := ⟨[(36, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row964 : Erdos1011Row := ⟨[(37, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row967 : Erdos1011Row := ⟨[(68, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row968 : Erdos1011Row := ⟨[(78, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row970 : Erdos1011Row := ⟨[(46, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row971 : Erdos1011Row := ⟨[(47, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row974 : Erdos1011Row := ⟨[(68, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row975 : Erdos1011Row := ⟨[(78, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk29 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row956,n41SharedS10A6L5StarR255J229T3Kind0Row957,n41SharedS10A6L5StarR255J229T3Kind0Row960,n41SharedS10A6L5StarR255J229T3Kind0Row961,n41SharedS10A6L5StarR255J229T3Kind0Row963,n41SharedS10A6L5StarR255J229T3Kind0Row964,n41SharedS10A6L5StarR255J229T3Kind0Row967,n41SharedS10A6L5StarR255J229T3Kind0Row968,n41SharedS10A6L5StarR255J229T3Kind0Row970,n41SharedS10A6L5StarR255J229T3Kind0Row971,n41SharedS10A6L5StarR255J229T3Kind0Row974,n41SharedS10A6L5StarR255J229T3Kind0Row975]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk29_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk29 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [956, 957, 960, 961, 963, 964, 967, 968, 970, 971, 974, 975] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk29_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk29, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk29_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row956_sub : n41SharedS10A6L5StarR255J229T3Kind0Row956 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk29_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row956_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row957_sub : n41SharedS10A6L5StarR255J229T3Kind0Row957 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row957_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row960_sub : n41SharedS10A6L5StarR255J229T3Kind0Row960 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row960_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row961_sub : n41SharedS10A6L5StarR255J229T3Kind0Row961 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row961_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row963_sub : n41SharedS10A6L5StarR255J229T3Kind0Row963 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row963_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row964_sub : n41SharedS10A6L5StarR255J229T3Kind0Row964 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row964_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row967_sub : n41SharedS10A6L5StarR255J229T3Kind0Row967 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row967_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row968_sub : n41SharedS10A6L5StarR255J229T3Kind0Row968 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row968_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row970_sub : n41SharedS10A6L5StarR255J229T3Kind0Row970 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row970_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row971_sub : n41SharedS10A6L5StarR255J229T3Kind0Row971 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row971_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row974_sub : n41SharedS10A6L5StarR255J229T3Kind0Row974 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row974_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row975_sub : n41SharedS10A6L5StarR255J229T3Kind0Row975 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row975_sub
end ProofLab.Erdos1011N41
