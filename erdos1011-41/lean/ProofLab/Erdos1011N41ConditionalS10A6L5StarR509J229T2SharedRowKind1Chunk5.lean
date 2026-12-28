import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row121 : Erdos1011Row := ⟨[(1837, (1 : Int)), (813, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row122 : Erdos1011Row := ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row123 : Erdos1011Row := ⟨[(1844, (1 : Int)), (820, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row124 : Erdos1011Row := ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row125 : Erdos1011Row := ⟨[(1848, (1 : Int)), (824, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row128 : Erdos1011Row := ⟨[(1862, (1 : Int)), (838, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row131 : Erdos1011Row := ⟨[(1868, (1 : Int)), (844, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row132 : Erdos1011Row := ⟨[(1869, (1 : Int)), (845, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row133 : Erdos1011Row := ⟨[(1870, (1 : Int)), (846, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row134 : Erdos1011Row := ⟨[(1876, (1 : Int)), (852, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row135 : Erdos1011Row := ⟨[(1878, (1 : Int)), (854, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row136 : Erdos1011Row := ⟨[(1880, (1 : Int)), (856, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind1Row121,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row122,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row123,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row124,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row125,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row128,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row131,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row132,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row133,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row134,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row135,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row136]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5 = erdos1011LPSelectRows (coverPreRows 10 5 509 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 509)) [121, 122, 123, 124, 125, 128, 131, 132, 133, 134, 135, 136] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row121_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row121 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row121_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row122_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row122 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row122_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row123_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row123 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row123_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row124_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row124 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row124_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row125_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row125 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row125_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row128_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row128 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row128_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row131_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row131 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row131_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row132_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row132 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row132_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row133_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row133 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row133_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row134_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row134 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row134_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row135_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row135 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row135_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row136_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row136 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row136_sub
end ProofLab.Erdos1011N41
