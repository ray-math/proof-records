import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row108 : Erdos1011Row := ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row109 : Erdos1011Row := ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row110 : Erdos1011Row := ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row111 : Erdos1011Row := ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row112 : Erdos1011Row := ⟨[(1956, (1 : Int)), (932, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row113 : Erdos1011Row := ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row114 : Erdos1011Row := ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row115 : Erdos1011Row := ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row116 : Erdos1011Row := ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row117 : Erdos1011Row := ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row118 : Erdos1011Row := ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row119 : Erdos1011Row := ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row108,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row109,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row110,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row111,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row112,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row113,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row114,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row115,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row116,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row117,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row118,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row119]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5 = erdos1011LPSelectRows (coverPreRows 10 7 503 2 (erdos1011CapUniverse 10 7 6) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 6 503)) [108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row108_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row108 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row108_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row109_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row109 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row109_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row110_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row110 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row110_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row111_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row111 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row111_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row112_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row112 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row112_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row113_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row113 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row113_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row114_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row114 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row114_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row115_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row115 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row115_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row116_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row116 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row116_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row117_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row117 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row117_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row118_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row118 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row118_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row119_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row119 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row119_sub
end ProofLab.Erdos1011N41
