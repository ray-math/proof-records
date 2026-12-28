import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1314 : Erdos1011Row := ⟨[(39, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1319 : Erdos1011Row := ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1323 : Erdos1011Row := ⟨[(35, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1324 : Erdos1011Row := ⟨[(36, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1325 : Erdos1011Row := ⟨[(39, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1331 : Erdos1011Row := ⟨[(15, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1332 : Erdos1011Row := ⟨[(16, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1334 : Erdos1011Row := ⟨[(35, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1335 : Erdos1011Row := ⟨[(36, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1336 : Erdos1011Row := ⟨[(39, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1341 : Erdos1011Row := ⟨[(45, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1342 : Erdos1011Row := ⟨[(46, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1314,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1319,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1323,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1324,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1325,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1331,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1332,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1334,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1335,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1336,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1341,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1342]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [1314, 1319, 1323, 1324, 1325, 1331, 1332, 1334, 1335, 1336, 1341, 1342] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1314_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1314 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1314_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1319_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1319 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1319_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1323_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1323 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1323_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1324_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1324 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1324_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1325_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1325 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1325_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1331_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1331 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1331_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1332_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1332 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1332_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1334_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1334 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1334_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1335_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1335 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1335_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1336_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1336 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1336_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1341_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1341 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1341_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1342_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1342 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1342_sub
end ProofLab.Erdos1011N41
