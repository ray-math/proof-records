import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1367 : Erdos1011Row := ⟨[(69, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1372 : Erdos1011Row := ⟨[(29, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1373 : Erdos1011Row := ⟨[(45, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1374 : Erdos1011Row := ⟨[(46, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1377 : Erdos1011Row := ⟨[(59, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1378 : Erdos1011Row := ⟨[(69, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1379 : Erdos1011Row := ⟨[(740, (1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1380 : Erdos1011Row := ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1383 : Erdos1011Row := ⟨[(9, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1384 : Erdos1011Row := ⟨[(79, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1385 : Erdos1011Row := ⟨[(742, (1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1386 : Erdos1011Row := ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk47 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1367,n41SharedS10A6L5StarR255J229T3Kind0Row1372,n41SharedS10A6L5StarR255J229T3Kind0Row1373,n41SharedS10A6L5StarR255J229T3Kind0Row1374,n41SharedS10A6L5StarR255J229T3Kind0Row1377,n41SharedS10A6L5StarR255J229T3Kind0Row1378,n41SharedS10A6L5StarR255J229T3Kind0Row1379,n41SharedS10A6L5StarR255J229T3Kind0Row1380,n41SharedS10A6L5StarR255J229T3Kind0Row1383,n41SharedS10A6L5StarR255J229T3Kind0Row1384,n41SharedS10A6L5StarR255J229T3Kind0Row1385,n41SharedS10A6L5StarR255J229T3Kind0Row1386]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk47_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk47 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1367, 1372, 1373, 1374, 1377, 1378, 1379, 1380, 1383, 1384, 1385, 1386] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk47_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk47, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk47_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1367_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1367 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk47_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1367_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1372_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1372 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1372_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1373_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1373 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1373_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1374_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1374 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1374_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1377_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1377 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1377_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1378_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1378 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1378_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1379_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1379 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1379_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1380_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1380 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1380_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1383_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1383 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1383_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1384_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1384 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1384_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1385_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1385 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1385_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1386_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1386 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1386_sub
end ProofLab.Erdos1011N41
