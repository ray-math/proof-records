import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row226 : Erdos1011Row := ⟨[(16, (1 : Int)), (198, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row240 : Erdos1011Row := ⟨[(35, (1 : Int)), (204, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row241 : Erdos1011Row := ⟨[(36, (1 : Int)), (204, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row244 : Erdos1011Row := ⟨[(3, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row247 : Erdos1011Row := ⟨[(35, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row248 : Erdos1011Row := ⟨[(36, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row252 : Erdos1011Row := ⟨[(15, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row253 : Erdos1011Row := ⟨[(16, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row254 : Erdos1011Row := ⟨[(35, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row255 : Erdos1011Row := ⟨[(36, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row258 : Erdos1011Row := ⟨[(45, (1 : Int)), (212, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row259 : Erdos1011Row := ⟨[(46, (1 : Int)), (212, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk5 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row226,n41SharedS10A6L5StarR255J229T3Kind0Row240,n41SharedS10A6L5StarR255J229T3Kind0Row241,n41SharedS10A6L5StarR255J229T3Kind0Row244,n41SharedS10A6L5StarR255J229T3Kind0Row247,n41SharedS10A6L5StarR255J229T3Kind0Row248,n41SharedS10A6L5StarR255J229T3Kind0Row252,n41SharedS10A6L5StarR255J229T3Kind0Row253,n41SharedS10A6L5StarR255J229T3Kind0Row254,n41SharedS10A6L5StarR255J229T3Kind0Row255,n41SharedS10A6L5StarR255J229T3Kind0Row258,n41SharedS10A6L5StarR255J229T3Kind0Row259]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk5_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [226, 240, 241, 244, 247, 248, 252, 253, 254, 255, 258, 259] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk5_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk5, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row226_sub : n41SharedS10A6L5StarR255J229T3Kind0Row226 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row226_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row240_sub : n41SharedS10A6L5StarR255J229T3Kind0Row240 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row240_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row241_sub : n41SharedS10A6L5StarR255J229T3Kind0Row241 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row241_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row244_sub : n41SharedS10A6L5StarR255J229T3Kind0Row244 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row244_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row247_sub : n41SharedS10A6L5StarR255J229T3Kind0Row247 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row247_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row248_sub : n41SharedS10A6L5StarR255J229T3Kind0Row248 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row248_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row252_sub : n41SharedS10A6L5StarR255J229T3Kind0Row252 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row252_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row253_sub : n41SharedS10A6L5StarR255J229T3Kind0Row253 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row253_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row254_sub : n41SharedS10A6L5StarR255J229T3Kind0Row254 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row254_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row255_sub : n41SharedS10A6L5StarR255J229T3Kind0Row255 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row255_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row258_sub : n41SharedS10A6L5StarR255J229T3Kind0Row258 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row258_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row259_sub : n41SharedS10A6L5StarR255J229T3Kind0Row259 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row259_sub
end ProofLab.Erdos1011N41
