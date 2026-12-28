import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1327 : Erdos1011Row := ⟨[(69, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1329 : Erdos1011Row := ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1332 : Erdos1011Row := ⟨[(9, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1333 : Erdos1011Row := ⟨[(35, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1334 : Erdos1011Row := ⟨[(36, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1337 : Erdos1011Row := ⟨[(59, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1338 : Erdos1011Row := ⟨[(69, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1341 : Erdos1011Row := ⟨[(15, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1342 : Erdos1011Row := ⟨[(16, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1344 : Erdos1011Row := ⟨[(35, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1345 : Erdos1011Row := ⟨[(36, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1348 : Erdos1011Row := ⟨[(59, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk54 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1327,n41SharedS10A6L5StarR127J101T3Kind0Row1329,n41SharedS10A6L5StarR127J101T3Kind0Row1332,n41SharedS10A6L5StarR127J101T3Kind0Row1333,n41SharedS10A6L5StarR127J101T3Kind0Row1334,n41SharedS10A6L5StarR127J101T3Kind0Row1337,n41SharedS10A6L5StarR127J101T3Kind0Row1338,n41SharedS10A6L5StarR127J101T3Kind0Row1341,n41SharedS10A6L5StarR127J101T3Kind0Row1342,n41SharedS10A6L5StarR127J101T3Kind0Row1344,n41SharedS10A6L5StarR127J101T3Kind0Row1345,n41SharedS10A6L5StarR127J101T3Kind0Row1348]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk54_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk54 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1327, 1329, 1332, 1333, 1334, 1337, 1338, 1341, 1342, 1344, 1345, 1348] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk54_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk54, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk54_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1327_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1327 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk54_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1327_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1329_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1329 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1329_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1332_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1332 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1332_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1333_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1333 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1333_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1334_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1334 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1334_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1337_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1337 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1337_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1338_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1338 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1338_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1341_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1341 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1341_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1342_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1342 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1342_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1344_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1344 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1344_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1345_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1345 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1345_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1348_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1348 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1348_sub
end ProofLab.Erdos1011N41
