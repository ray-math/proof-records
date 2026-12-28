import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1292 : Erdos1011Row := ⟨[(9, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1294 : Erdos1011Row := ⟨[(59, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1295 : Erdos1011Row := ⟨[(69, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1297 : Erdos1011Row := ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1298 : Erdos1011Row := ⟨[(16, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1301 : Erdos1011Row := ⟨[(59, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1302 : Erdos1011Row := ⟨[(69, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1306 : Erdos1011Row := ⟨[(29, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1308 : Erdos1011Row := ⟨[(59, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1309 : Erdos1011Row := ⟨[(69, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1314 : Erdos1011Row := ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1317 : Erdos1011Row := ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk54 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1292,n41SharedS10A6L5StarR127J101T2Kind0Row1294,n41SharedS10A6L5StarR127J101T2Kind0Row1295,n41SharedS10A6L5StarR127J101T2Kind0Row1297,n41SharedS10A6L5StarR127J101T2Kind0Row1298,n41SharedS10A6L5StarR127J101T2Kind0Row1301,n41SharedS10A6L5StarR127J101T2Kind0Row1302,n41SharedS10A6L5StarR127J101T2Kind0Row1306,n41SharedS10A6L5StarR127J101T2Kind0Row1308,n41SharedS10A6L5StarR127J101T2Kind0Row1309,n41SharedS10A6L5StarR127J101T2Kind0Row1314,n41SharedS10A6L5StarR127J101T2Kind0Row1317]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk54_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk54 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1292, 1294, 1295, 1297, 1298, 1301, 1302, 1306, 1308, 1309, 1314, 1317] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk54_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk54, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk54_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1292_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1292 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk54_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1292_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1294_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1294 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1294_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1295_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1295 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1295_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1297_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1297 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1297_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1298_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1298 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1298_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1301_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1301 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1301_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1302_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1302 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1302_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1306_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1306 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1306_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1308_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1308 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1308_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1309_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1309 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1309_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1314_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1314 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1314_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1317_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1317 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1317_sub
end ProofLab.Erdos1011N41
