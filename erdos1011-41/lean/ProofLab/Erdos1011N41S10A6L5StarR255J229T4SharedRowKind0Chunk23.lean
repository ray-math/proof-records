import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row892 : Erdos1011Row := ⟨[(78, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row897 : Erdos1011Row := ⟨[(28, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row898 : Erdos1011Row := ⟨[(45, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row899 : Erdos1011Row := ⟨[(47, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row902 : Erdos1011Row := ⟨[(58, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row903 : Erdos1011Row := ⟨[(78, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row911 : Erdos1011Row := ⟨[(8, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row916 : Erdos1011Row := ⟨[(16, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row917 : Erdos1011Row := ⟨[(17, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row933 : Erdos1011Row := ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row936 : Erdos1011Row := ⟨[(28, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row938 : Erdos1011Row := ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk23 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row892,n41SharedS10A6L5StarR255J229T4Kind0Row897,n41SharedS10A6L5StarR255J229T4Kind0Row898,n41SharedS10A6L5StarR255J229T4Kind0Row899,n41SharedS10A6L5StarR255J229T4Kind0Row902,n41SharedS10A6L5StarR255J229T4Kind0Row903,n41SharedS10A6L5StarR255J229T4Kind0Row911,n41SharedS10A6L5StarR255J229T4Kind0Row916,n41SharedS10A6L5StarR255J229T4Kind0Row917,n41SharedS10A6L5StarR255J229T4Kind0Row933,n41SharedS10A6L5StarR255J229T4Kind0Row936,n41SharedS10A6L5StarR255J229T4Kind0Row938]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk23_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk23 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [892, 897, 898, 899, 902, 903, 911, 916, 917, 933, 936, 938] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk23_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk23, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk23_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row892_sub : n41SharedS10A6L5StarR255J229T4Kind0Row892 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk23_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row892_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row897_sub : n41SharedS10A6L5StarR255J229T4Kind0Row897 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row897_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row898_sub : n41SharedS10A6L5StarR255J229T4Kind0Row898 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row898_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row899_sub : n41SharedS10A6L5StarR255J229T4Kind0Row899 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row899_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row902_sub : n41SharedS10A6L5StarR255J229T4Kind0Row902 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row902_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row903_sub : n41SharedS10A6L5StarR255J229T4Kind0Row903 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row903_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row911_sub : n41SharedS10A6L5StarR255J229T4Kind0Row911 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row911_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row916_sub : n41SharedS10A6L5StarR255J229T4Kind0Row916 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row916_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row917_sub : n41SharedS10A6L5StarR255J229T4Kind0Row917 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row917_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row933_sub : n41SharedS10A6L5StarR255J229T4Kind0Row933 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row933_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row936_sub : n41SharedS10A6L5StarR255J229T4Kind0Row936 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row936_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row938_sub : n41SharedS10A6L5StarR255J229T4Kind0Row938 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row938_sub
end ProofLab.Erdos1011N41
