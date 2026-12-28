import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1313 : Erdos1011Row := ⟨[(9, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1314 : Erdos1011Row := ⟨[(79, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1315 : Erdos1011Row := ⟨[(742, (1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1316 : Erdos1011Row := ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1317 : Erdos1011Row := ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1318 : Erdos1011Row := ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1321 : Erdos1011Row := ⟨[(29, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1322 : Erdos1011Row := ⟨[(79, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1326 : Erdos1011Row := ⟨[(9, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1328 : Erdos1011Row := ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1329 : Erdos1011Row := ⟨[(79, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1330 : Erdos1011Row := ⟨[(748, (1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row1313,n41SharedConditionalS10A5L5R509J229T2Kind0Row1314,n41SharedConditionalS10A5L5R509J229T2Kind0Row1315,n41SharedConditionalS10A5L5R509J229T2Kind0Row1316,n41SharedConditionalS10A5L5R509J229T2Kind0Row1317,n41SharedConditionalS10A5L5R509J229T2Kind0Row1318,n41SharedConditionalS10A5L5R509J229T2Kind0Row1321,n41SharedConditionalS10A5L5R509J229T2Kind0Row1322,n41SharedConditionalS10A5L5R509J229T2Kind0Row1326,n41SharedConditionalS10A5L5R509J229T2Kind0Row1328,n41SharedConditionalS10A5L5R509J229T2Kind0Row1329,n41SharedConditionalS10A5L5R509J229T2Kind0Row1330]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [1313, 1314, 1315, 1316, 1317, 1318, 1321, 1322, 1326, 1328, 1329, 1330] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1313_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1313 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1313_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1314_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1314 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1314_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1315_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1315 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1315_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1316_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1316 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1316_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1317_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1317 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1317_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1318_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1318 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1318_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1321_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1321 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1321_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1322_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1322 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1322_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1326_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1326 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1326_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1328_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1328 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1328_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1329_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1329 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1329_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1330_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1330 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1330_sub
end ProofLab.Erdos1011N41
