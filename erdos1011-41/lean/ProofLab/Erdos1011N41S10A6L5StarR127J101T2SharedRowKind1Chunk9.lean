import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind1Row145 : Erdos1011Row := ⟨[(1669, (1 : Int)), (645, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row146 : Erdos1011Row := ⟨[(1670, (1 : Int)), (646, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row147 : Erdos1011Row := ⟨[(1672, (1 : Int)), (648, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row148 : Erdos1011Row := ⟨[(1673, (1 : Int)), (649, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row149 : Erdos1011Row := ⟨[(1676, (1 : Int)), (652, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row150 : Erdos1011Row := ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row151 : Erdos1011Row := ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row152 : Erdos1011Row := ⟨[(1684, (1 : Int)), (660, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row153 : Erdos1011Row := ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row154 : Erdos1011Row := ⟨[(1688, (1 : Int)), (664, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row156 : Erdos1011Row := ⟨[(1701, (1 : Int)), (677, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind1Row157 : Erdos1011Row := ⟨[(1702, (1 : Int)), (678, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind1Chunk9 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind1Row145,n41SharedS10A6L5StarR127J101T2Kind1Row146,n41SharedS10A6L5StarR127J101T2Kind1Row147,n41SharedS10A6L5StarR127J101T2Kind1Row148,n41SharedS10A6L5StarR127J101T2Kind1Row149,n41SharedS10A6L5StarR127J101T2Kind1Row150,n41SharedS10A6L5StarR127J101T2Kind1Row151,n41SharedS10A6L5StarR127J101T2Kind1Row152,n41SharedS10A6L5StarR127J101T2Kind1Row153,n41SharedS10A6L5StarR127J101T2Kind1Row154,n41SharedS10A6L5StarR127J101T2Kind1Row156,n41SharedS10A6L5StarR127J101T2Kind1Row157]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind1Chunk9_eq : n41SharedS10A6L5StarR127J101T2Kind1Chunk9 = erdos1011LPSelectRows (coverPreRows 10 5 127 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 156, 157] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind1Chunk9_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind1Chunk9, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind1Chunk9_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind1Row145_sub : n41SharedS10A6L5StarR127J101T2Kind1Row145 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk9_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row145_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row146_sub : n41SharedS10A6L5StarR127J101T2Kind1Row146 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row146_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row147_sub : n41SharedS10A6L5StarR127J101T2Kind1Row147 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row147_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row148_sub : n41SharedS10A6L5StarR127J101T2Kind1Row148 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row148_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row149_sub : n41SharedS10A6L5StarR127J101T2Kind1Row149 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row149_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row150_sub : n41SharedS10A6L5StarR127J101T2Kind1Row150 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row150_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row151_sub : n41SharedS10A6L5StarR127J101T2Kind1Row151 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row151_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row152_sub : n41SharedS10A6L5StarR127J101T2Kind1Row152 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row152_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row153_sub : n41SharedS10A6L5StarR127J101T2Kind1Row153 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row153_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row154_sub : n41SharedS10A6L5StarR127J101T2Kind1Row154 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row154_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row156_sub : n41SharedS10A6L5StarR127J101T2Kind1Row156 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row156_sub
theorem n41SharedS10A6L5StarR127J101T2Kind1Row157_sub : n41SharedS10A6L5StarR127J101T2Kind1Row157 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind1Row157_sub
end ProofLab.Erdos1011N41
