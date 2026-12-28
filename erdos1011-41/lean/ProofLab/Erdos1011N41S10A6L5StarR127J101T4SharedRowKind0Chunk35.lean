import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row1308 : Erdos1011Row := ⟨[(59, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1309 : Erdos1011Row := ⟨[(69, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1314 : Erdos1011Row := ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1317 : Erdos1011Row := ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1319 : Erdos1011Row := ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1320 : Erdos1011Row := ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1322 : Erdos1011Row := ⟨[(35, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1323 : Erdos1011Row := ⟨[(36, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1326 : Erdos1011Row := ⟨[(59, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1327 : Erdos1011Row := ⟨[(69, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1329 : Erdos1011Row := ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1332 : Erdos1011Row := ⟨[(9, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk35 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row1308,n41SharedS10A6L5StarR127J101T4Kind0Row1309,n41SharedS10A6L5StarR127J101T4Kind0Row1314,n41SharedS10A6L5StarR127J101T4Kind0Row1317,n41SharedS10A6L5StarR127J101T4Kind0Row1319,n41SharedS10A6L5StarR127J101T4Kind0Row1320,n41SharedS10A6L5StarR127J101T4Kind0Row1322,n41SharedS10A6L5StarR127J101T4Kind0Row1323,n41SharedS10A6L5StarR127J101T4Kind0Row1326,n41SharedS10A6L5StarR127J101T4Kind0Row1327,n41SharedS10A6L5StarR127J101T4Kind0Row1329,n41SharedS10A6L5StarR127J101T4Kind0Row1332]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk35_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk35 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [1308, 1309, 1314, 1317, 1319, 1320, 1322, 1323, 1326, 1327, 1329, 1332] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk35_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk35, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk35_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1308_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1308 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk35_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1308_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1309_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1309 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1309_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1314_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1314 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1314_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1317_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1317 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1317_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1319_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1319 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1319_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1320_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1320 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1320_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1322_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1322 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1322_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1323_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1323 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1323_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1326_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1326 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1326_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1327_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1327 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1327_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1329_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1329 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1329_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1332_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1332 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1332_sub
end ProofLab.Erdos1011N41
