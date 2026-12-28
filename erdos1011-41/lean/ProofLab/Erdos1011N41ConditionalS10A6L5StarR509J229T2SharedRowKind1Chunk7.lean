import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row158 : Erdos1011Row := ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row160 : Erdos1011Row := ⟨[(1957, (1 : Int)), (933, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row161 : Erdos1011Row := ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row162 : Erdos1011Row := ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row163 : Erdos1011Row := ⟨[(1961, (1 : Int)), (937, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row164 : Erdos1011Row := ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row165 : Erdos1011Row := ⟨[(1965, (1 : Int)), (941, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row166 : Erdos1011Row := ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row167 : Erdos1011Row := ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row168 : Erdos1011Row := ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row169 : Erdos1011Row := ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row171 : Erdos1011Row := ⟨[(1989, (1 : Int)), (965, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind1Row158,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row160,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row161,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row162,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row163,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row164,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row165,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row166,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row167,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row168,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row169,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row171]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7 = erdos1011LPSelectRows (coverPreRows 10 5 509 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 509)) [158, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 171] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row158_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row158 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row158_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row160_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row160 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row160_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row161_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row161 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row161_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row162_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row162 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row162_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row163_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row163 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row163_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row164_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row164 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row164_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row165_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row165 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row165_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row166_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row166 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row166_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row167_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row167 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row167_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row168_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row168 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row168_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row169_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row169 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row169_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row171_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row171 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row171_sub
end ProofLab.Erdos1011N41
