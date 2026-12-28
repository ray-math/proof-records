import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row300 : Erdos1011Row := ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row301 : Erdos1011Row := ⟨[(47, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row305 : Erdos1011Row := ⟨[(47, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row313 : Erdos1011Row := ⟨[(15, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row314 : Erdos1011Row := ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row328 : Erdos1011Row := ⟨[(35, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row329 : Erdos1011Row := ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row332 : Erdos1011Row := ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row335 : Erdos1011Row := ⟨[(35, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row336 : Erdos1011Row := ⟨[(37, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row340 : Erdos1011Row := ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row341 : Erdos1011Row := ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk7 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row300,n41SharedS10A6L5StarR255J229T3Kind0Row301,n41SharedS10A6L5StarR255J229T3Kind0Row305,n41SharedS10A6L5StarR255J229T3Kind0Row313,n41SharedS10A6L5StarR255J229T3Kind0Row314,n41SharedS10A6L5StarR255J229T3Kind0Row328,n41SharedS10A6L5StarR255J229T3Kind0Row329,n41SharedS10A6L5StarR255J229T3Kind0Row332,n41SharedS10A6L5StarR255J229T3Kind0Row335,n41SharedS10A6L5StarR255J229T3Kind0Row336,n41SharedS10A6L5StarR255J229T3Kind0Row340,n41SharedS10A6L5StarR255J229T3Kind0Row341]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk7_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [300, 301, 305, 313, 314, 328, 329, 332, 335, 336, 340, 341] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk7_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk7, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row300_sub : n41SharedS10A6L5StarR255J229T3Kind0Row300 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row300_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row301_sub : n41SharedS10A6L5StarR255J229T3Kind0Row301 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row301_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row305_sub : n41SharedS10A6L5StarR255J229T3Kind0Row305 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row305_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row313_sub : n41SharedS10A6L5StarR255J229T3Kind0Row313 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row313_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row314_sub : n41SharedS10A6L5StarR255J229T3Kind0Row314 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row314_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row328_sub : n41SharedS10A6L5StarR255J229T3Kind0Row328 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row328_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row329_sub : n41SharedS10A6L5StarR255J229T3Kind0Row329 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row329_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row332_sub : n41SharedS10A6L5StarR255J229T3Kind0Row332 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row332_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row335_sub : n41SharedS10A6L5StarR255J229T3Kind0Row335 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row335_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row336_sub : n41SharedS10A6L5StarR255J229T3Kind0Row336 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row336_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row340_sub : n41SharedS10A6L5StarR255J229T3Kind0Row340 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row340_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row341_sub : n41SharedS10A6L5StarR255J229T3Kind0Row341 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row341_sub
end ProofLab.Erdos1011N41
