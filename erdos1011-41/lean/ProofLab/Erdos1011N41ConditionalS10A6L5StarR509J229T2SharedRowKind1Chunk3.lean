import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row78 : Erdos1011Row := ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row80 : Erdos1011Row := ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row81 : Erdos1011Row := ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row84 : Erdos1011Row := ⟨[(1734, (1 : Int)), (710, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row87 : Erdos1011Row := ⟨[(1740, (1 : Int)), (716, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row88 : Erdos1011Row := ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row89 : Erdos1011Row := ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row90 : Erdos1011Row := ⟨[(1748, (1 : Int)), (724, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row91 : Erdos1011Row := ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row92 : Erdos1011Row := ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row95 : Erdos1011Row := ⟨[(1766, (1 : Int)), (742, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row99 : Erdos1011Row := ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind1Row78,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row80,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row81,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row84,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row87,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row88,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row89,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row90,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row91,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row92,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row95,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row99]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3 = erdos1011LPSelectRows (coverPreRows 10 5 509 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 509)) [78, 80, 81, 84, 87, 88, 89, 90, 91, 92, 95, 99] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row78_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row78 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row78_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row80_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row80 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row80_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row81_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row81 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row81_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row84_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row84 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row84_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row87_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row87 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row87_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row88_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row88 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row88_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row89_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row89 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row89_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row90_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row90 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row90_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row91_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row91 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row91_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row92_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row92 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row92_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row95_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row95 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row95_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row99_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row99 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row99_sub
end ProofLab.Erdos1011N41
