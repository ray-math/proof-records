import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row100 : Erdos1011Row := ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row102 : Erdos1011Row := ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row103 : Erdos1011Row := ⟨[(1784, (1 : Int)), (760, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row106 : Erdos1011Row := ⟨[(1798, (1 : Int)), (774, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row109 : Erdos1011Row := ⟨[(1804, (1 : Int)), (780, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row110 : Erdos1011Row := ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row111 : Erdos1011Row := ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row112 : Erdos1011Row := ⟨[(1812, (1 : Int)), (788, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row113 : Erdos1011Row := ⟨[(1814, (1 : Int)), (790, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row114 : Erdos1011Row := ⟨[(1816, (1 : Int)), (792, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row117 : Erdos1011Row := ⟨[(1830, (1 : Int)), (806, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row120 : Erdos1011Row := ⟨[(1836, (1 : Int)), (812, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind1Row100,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row102,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row103,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row106,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row109,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row110,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row111,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row112,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row113,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row114,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row117,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row120]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4 = erdos1011LPSelectRows (coverPreRows 10 5 509 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 509)) [100, 102, 103, 106, 109, 110, 111, 112, 113, 114, 117, 120] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row100_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row100 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row100_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row102_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row102 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row102_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row103_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row103 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row103_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row106_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row106 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row106_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row109_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row109 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row109_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row110_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row110 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row110_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row111_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row111 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row111_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row112_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row112 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row112_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row113_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row113 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row113_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row114_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row114 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row114_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row117_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row117 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row117_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row120_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row120 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row120_sub
end ProofLab.Erdos1011N41
