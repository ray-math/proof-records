import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind1Row291 : Erdos1011Row := ⟨[(2089, (1 : Int)), (1065, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row292 : Erdos1011Row := ⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row293 : Erdos1011Row := ⟨[(2093, (1 : Int)), (1069, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row294 : Erdos1011Row := ⟨[(2094, (1 : Int)), (1070, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row295 : Erdos1011Row := ⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row296 : Erdos1011Row := ⟨[(2102, (1 : Int)), (1078, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row297 : Erdos1011Row := ⟨[(2104, (1 : Int)), (1080, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row298 : Erdos1011Row := ⟨[(2116, (1 : Int)), (1092, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row299 : Erdos1011Row := ⟨[(2117, (1 : Int)), (1093, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row300 : Erdos1011Row := ⟨[(2118, (1 : Int)), (1094, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row301 : Erdos1011Row := ⟨[(2120, (1 : Int)), (1096, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row302 : Erdos1011Row := ⟨[(2124, (1 : Int)), (1100, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind1Chunk20 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind1Row291,n41SharedS10A6L5StarR127J101T3Kind1Row292,n41SharedS10A6L5StarR127J101T3Kind1Row293,n41SharedS10A6L5StarR127J101T3Kind1Row294,n41SharedS10A6L5StarR127J101T3Kind1Row295,n41SharedS10A6L5StarR127J101T3Kind1Row296,n41SharedS10A6L5StarR127J101T3Kind1Row297,n41SharedS10A6L5StarR127J101T3Kind1Row298,n41SharedS10A6L5StarR127J101T3Kind1Row299,n41SharedS10A6L5StarR127J101T3Kind1Row300,n41SharedS10A6L5StarR127J101T3Kind1Row301,n41SharedS10A6L5StarR127J101T3Kind1Row302]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind1Chunk20_eq : n41SharedS10A6L5StarR127J101T3Kind1Chunk20 = erdos1011LPSelectRows (coverPreRows 10 5 127 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind1Chunk20_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind1Chunk20, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind1Chunk20_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind1Row291_sub : n41SharedS10A6L5StarR127J101T3Kind1Row291 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk20_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row291_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row292_sub : n41SharedS10A6L5StarR127J101T3Kind1Row292 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk20_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row292_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row293_sub : n41SharedS10A6L5StarR127J101T3Kind1Row293 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row293_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row294_sub : n41SharedS10A6L5StarR127J101T3Kind1Row294 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row294_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row295_sub : n41SharedS10A6L5StarR127J101T3Kind1Row295 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row295_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row296_sub : n41SharedS10A6L5StarR127J101T3Kind1Row296 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row296_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row297_sub : n41SharedS10A6L5StarR127J101T3Kind1Row297 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row297_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row298_sub : n41SharedS10A6L5StarR127J101T3Kind1Row298 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row298_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row299_sub : n41SharedS10A6L5StarR127J101T3Kind1Row299 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row299_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row300_sub : n41SharedS10A6L5StarR127J101T3Kind1Row300 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row300_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row301_sub : n41SharedS10A6L5StarR127J101T3Kind1Row301 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row301_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row302_sub : n41SharedS10A6L5StarR127J101T3Kind1Row302 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row302_sub
end ProofLab.Erdos1011N41
