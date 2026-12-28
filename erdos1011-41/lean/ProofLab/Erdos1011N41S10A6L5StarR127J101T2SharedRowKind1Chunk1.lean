import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind1Row20 : Erdos1011Row := ⟨[(1300, (1 : Int)), (276, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row21 : Erdos1011Row := ⟨[(1302, (1 : Int)), (278, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row22 : Erdos1011Row := ⟨[(1304, (1 : Int)), (280, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row24 : Erdos1011Row := ⟨[(1317, (1 : Int)), (293, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row25 : Erdos1011Row := ⟨[(1318, (1 : Int)), (294, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row26 : Erdos1011Row := ⟨[(1320, (1 : Int)), (296, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row27 : Erdos1011Row := ⟨[(1321, (1 : Int)), (297, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row28 : Erdos1011Row := ⟨[(1324, (1 : Int)), (300, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row29 : Erdos1011Row := ⟨[(1325, (1 : Int)), (301, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row30 : Erdos1011Row := ⟨[(1326, (1 : Int)), (302, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row31 : Erdos1011Row := ⟨[(1332, (1 : Int)), (308, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row32 : Erdos1011Row := ⟨[(1334, (1 : Int)), (310, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind1Chunk1 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind1Row20,n41SharedS10A6L5StarR127J101T2Kind1Row21,n41SharedS10A6L5StarR127J101T2Kind1Row22,n41SharedS10A6L5StarR127J101T2Kind1Row24,n41SharedS10A6L5StarR127J101T2Kind1Row25,n41SharedS10A6L5StarR127J101T2Kind1Row26,n41SharedS10A6L5StarR127J101T2Kind1Row27,n41SharedS10A6L5StarR127J101T2Kind1Row28,n41SharedS10A6L5StarR127J101T2Kind1Row29,n41SharedS10A6L5StarR127J101T2Kind1Row30,n41SharedS10A6L5StarR127J101T2Kind1Row31,n41SharedS10A6L5StarR127J101T2Kind1Row32]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind1Chunk1_eq : n41SharedS10A6L5StarR127J101T2Kind1Chunk1 = erdos1011LPSelectRows (coverPreRows 10 5 127 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind1Chunk1_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind1Chunk1, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind1Chunk1_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind1Row20_sub : n41SharedS10A6L5StarR127J101T2Kind1Row20 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row20_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row21_sub : n41SharedS10A6L5StarR127J101T2Kind1Row21 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row21_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row22_sub : n41SharedS10A6L5StarR127J101T2Kind1Row22 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row22_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row24_sub : n41SharedS10A6L5StarR127J101T2Kind1Row24 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row24_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row25_sub : n41SharedS10A6L5StarR127J101T2Kind1Row25 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row25_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row26_sub : n41SharedS10A6L5StarR127J101T2Kind1Row26 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row26_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row27_sub : n41SharedS10A6L5StarR127J101T2Kind1Row27 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row27_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row28_sub : n41SharedS10A6L5StarR127J101T2Kind1Row28 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row28_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row29_sub : n41SharedS10A6L5StarR127J101T2Kind1Row29 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row29_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row30_sub : n41SharedS10A6L5StarR127J101T2Kind1Row30 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row30_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row31_sub : n41SharedS10A6L5StarR127J101T2Kind1Row31 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row31_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row32_sub : n41SharedS10A6L5StarR127J101T2Kind1Row32 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row32_sub
end ProofLab.Erdos1011N41
