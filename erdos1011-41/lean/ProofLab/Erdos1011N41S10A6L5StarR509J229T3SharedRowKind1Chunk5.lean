import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind1Row91 : Erdos1011Row := ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row92 : Erdos1011Row := ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row95 : Erdos1011Row := ⟨[(1766, (1 : Int)), (742, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row98 : Erdos1011Row := ⟨[(1772, (1 : Int)), (748, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row99 : Erdos1011Row := ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row100 : Erdos1011Row := ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row101 : Erdos1011Row := ⟨[(1780, (1 : Int)), (756, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row102 : Erdos1011Row := ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row103 : Erdos1011Row := ⟨[(1784, (1 : Int)), (760, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row106 : Erdos1011Row := ⟨[(1798, (1 : Int)), (774, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row109 : Erdos1011Row := ⟨[(1804, (1 : Int)), (780, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind1Row110 : Erdos1011Row := ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind1Chunk5 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind1Row91,n41SharedS10A6L5StarR509J229T3Kind1Row92,n41SharedS10A6L5StarR509J229T3Kind1Row95,n41SharedS10A6L5StarR509J229T3Kind1Row98,n41SharedS10A6L5StarR509J229T3Kind1Row99,n41SharedS10A6L5StarR509J229T3Kind1Row100,n41SharedS10A6L5StarR509J229T3Kind1Row101,n41SharedS10A6L5StarR509J229T3Kind1Row102,n41SharedS10A6L5StarR509J229T3Kind1Row103,n41SharedS10A6L5StarR509J229T3Kind1Row106,n41SharedS10A6L5StarR509J229T3Kind1Row109,n41SharedS10A6L5StarR509J229T3Kind1Row110]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind1Chunk5_eq : n41SharedS10A6L5StarR509J229T3Kind1Chunk5 = erdos1011LPSelectRows (coverPreRows 10 5 509 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 509)) [91, 92, 95, 98, 99, 100, 101, 102, 103, 106, 109, 110] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind1Chunk5_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind1Chunk5, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind1Chunk5_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind1Row91_sub : n41SharedS10A6L5StarR509J229T3Kind1Row91 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row91_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row92_sub : n41SharedS10A6L5StarR509J229T3Kind1Row92 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row92_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row95_sub : n41SharedS10A6L5StarR509J229T3Kind1Row95 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row95_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row98_sub : n41SharedS10A6L5StarR509J229T3Kind1Row98 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row98_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row99_sub : n41SharedS10A6L5StarR509J229T3Kind1Row99 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row99_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row100_sub : n41SharedS10A6L5StarR509J229T3Kind1Row100 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row100_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row101_sub : n41SharedS10A6L5StarR509J229T3Kind1Row101 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row101_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row102_sub : n41SharedS10A6L5StarR509J229T3Kind1Row102 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row102_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row103_sub : n41SharedS10A6L5StarR509J229T3Kind1Row103 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row103_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row106_sub : n41SharedS10A6L5StarR509J229T3Kind1Row106 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row106_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row109_sub : n41SharedS10A6L5StarR509J229T3Kind1Row109 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row109_sub
theorem n41SharedS10A6L5StarR509J229T3Kind1Row110_sub : n41SharedS10A6L5StarR509J229T3Kind1Row110 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind1Row110_sub
end ProofLab.Erdos1011N41
