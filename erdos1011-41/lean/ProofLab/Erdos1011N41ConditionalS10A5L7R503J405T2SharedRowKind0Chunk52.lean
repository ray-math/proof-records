import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1325 : Erdos1011Row := ⟨[(69, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1327 : Erdos1011Row := ⟨[(79, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1328 : Erdos1011Row := ⟨[(89, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1330 : Erdos1011Row := ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1331 : Erdos1011Row := ⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1332 : Erdos1011Row := ⟨[(18, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1334 : Erdos1011Row := ⟨[(67, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1335 : Erdos1011Row := ⟨[(68, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1336 : Erdos1011Row := ⟨[(69, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1338 : Erdos1011Row := ⟨[(79, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1339 : Erdos1011Row := ⟨[(89, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1341 : Erdos1011Row := ⟨[(26, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row1325,n41SharedConditionalS10A5L7R503J405T2Kind0Row1327,n41SharedConditionalS10A5L7R503J405T2Kind0Row1328,n41SharedConditionalS10A5L7R503J405T2Kind0Row1330,n41SharedConditionalS10A5L7R503J405T2Kind0Row1331,n41SharedConditionalS10A5L7R503J405T2Kind0Row1332,n41SharedConditionalS10A5L7R503J405T2Kind0Row1334,n41SharedConditionalS10A5L7R503J405T2Kind0Row1335,n41SharedConditionalS10A5L7R503J405T2Kind0Row1336,n41SharedConditionalS10A5L7R503J405T2Kind0Row1338,n41SharedConditionalS10A5L7R503J405T2Kind0Row1339,n41SharedConditionalS10A5L7R503J405T2Kind0Row1341]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [1325, 1327, 1328, 1330, 1331, 1332, 1334, 1335, 1336, 1338, 1339, 1341] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1325_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1325 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1325_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1327_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1327 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1327_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1328_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1328 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1328_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1330_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1330 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1330_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1331_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1331 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1331_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1332_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1332 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1332_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1334_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1334 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1334_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1335_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1335 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1335_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1336_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1336 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1336_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1338_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1338 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1338_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1339_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1339 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1339_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1341_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1341 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1341_sub
end ProofLab.Erdos1011N41
