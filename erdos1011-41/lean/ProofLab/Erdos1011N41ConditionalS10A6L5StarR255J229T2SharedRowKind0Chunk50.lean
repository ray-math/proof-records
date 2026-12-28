import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1384 : Erdos1011Row := ⟨[(79, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1385 : Erdos1011Row := ⟨[(742, (1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1386 : Erdos1011Row := ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1387 : Erdos1011Row := ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1388 : Erdos1011Row := ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1392 : Erdos1011Row := ⟨[(79, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1396 : Erdos1011Row := ⟨[(9, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1398 : Erdos1011Row := ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1399 : Erdos1011Row := ⟨[(79, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1400 : Erdos1011Row := ⟨[(748, (1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1401 : Erdos1011Row := ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1402 : Erdos1011Row := ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1384,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1385,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1386,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1387,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1388,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1392,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1396,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1398,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1399,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1400,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1401,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1402]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1384, 1385, 1386, 1387, 1388, 1392, 1396, 1398, 1399, 1400, 1401, 1402] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1384_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1384 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1384_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1385_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1385 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1385_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1386_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1386 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1386_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1387_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1387 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1387_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1388_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1388 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1388_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1392_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1392 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1392_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1396_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1396 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1396_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1398_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1398 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1398_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1399_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1399 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1399_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1400_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1400 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1400_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1401_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1401 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1401_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1402_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1402 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1402_sub
end ProofLab.Erdos1011N41
