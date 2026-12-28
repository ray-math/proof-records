import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind1Row260 : Erdos1011Row := ⟨[(1997, (1 : Int)), (973, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row261 : Erdos1011Row := ⟨[(1998, (1 : Int)), (974, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row262 : Erdos1011Row := ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row263 : Erdos1011Row := ⟨[(2006, (1 : Int)), (982, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row264 : Erdos1011Row := ⟨[(2008, (1 : Int)), (984, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row266 : Erdos1011Row := ⟨[(2021, (1 : Int)), (997, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row268 : Erdos1011Row := ⟨[(2024, (1 : Int)), (1000, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row269 : Erdos1011Row := ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row270 : Erdos1011Row := ⟨[(2028, (1 : Int)), (1004, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row271 : Erdos1011Row := ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row272 : Erdos1011Row := ⟨[(2030, (1 : Int)), (1006, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row273 : Erdos1011Row := ⟨[(2036, (1 : Int)), (1012, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind1Chunk18 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind1Row260,n41SharedS10A6L5StarR127J101T2Kind1Row261,n41SharedS10A6L5StarR127J101T2Kind1Row262,n41SharedS10A6L5StarR127J101T2Kind1Row263,n41SharedS10A6L5StarR127J101T2Kind1Row264,n41SharedS10A6L5StarR127J101T2Kind1Row266,n41SharedS10A6L5StarR127J101T2Kind1Row268,n41SharedS10A6L5StarR127J101T2Kind1Row269,n41SharedS10A6L5StarR127J101T2Kind1Row270,n41SharedS10A6L5StarR127J101T2Kind1Row271,n41SharedS10A6L5StarR127J101T2Kind1Row272,n41SharedS10A6L5StarR127J101T2Kind1Row273]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind1Chunk18_eq : n41SharedS10A6L5StarR127J101T2Kind1Chunk18 = erdos1011LPSelectRows (coverPreRows 10 5 127 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [260, 261, 262, 263, 264, 266, 268, 269, 270, 271, 272, 273] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind1Chunk18_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind1Chunk18, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind1Chunk18_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind1Row260_sub : n41SharedS10A6L5StarR127J101T2Kind1Row260 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk18_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row260_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row261_sub : n41SharedS10A6L5StarR127J101T2Kind1Row261 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk18_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row261_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row262_sub : n41SharedS10A6L5StarR127J101T2Kind1Row262 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row262_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row263_sub : n41SharedS10A6L5StarR127J101T2Kind1Row263 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row263_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row264_sub : n41SharedS10A6L5StarR127J101T2Kind1Row264 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row264_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row266_sub : n41SharedS10A6L5StarR127J101T2Kind1Row266 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row266_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row268_sub : n41SharedS10A6L5StarR127J101T2Kind1Row268 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row268_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row269_sub : n41SharedS10A6L5StarR127J101T2Kind1Row269 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row269_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row270_sub : n41SharedS10A6L5StarR127J101T2Kind1Row270 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row270_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row271_sub : n41SharedS10A6L5StarR127J101T2Kind1Row271 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row271_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row272_sub : n41SharedS10A6L5StarR127J101T2Kind1Row272 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row272_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row273_sub : n41SharedS10A6L5StarR127J101T2Kind1Row273 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row273_sub
end ProofLab.Erdos1011N41
