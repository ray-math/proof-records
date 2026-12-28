import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1236 : Erdos1011Row := ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1242 : Erdos1011Row := ⟨[(9, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1245 : Erdos1011Row := ⟨[(49, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1247 : Erdos1011Row := ⟨[(79, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1248 : Erdos1011Row := ⟨[(89, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1250 : Erdos1011Row := ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1251 : Erdos1011Row := ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1252 : Erdos1011Row := ⟨[(18, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1256 : Erdos1011Row := ⟨[(49, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1258 : Erdos1011Row := ⟨[(79, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1259 : Erdos1011Row := ⟨[(89, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1264 : Erdos1011Row := ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row1236,n41SharedConditionalS10A5L7R503J405T2Kind0Row1242,n41SharedConditionalS10A5L7R503J405T2Kind0Row1245,n41SharedConditionalS10A5L7R503J405T2Kind0Row1247,n41SharedConditionalS10A5L7R503J405T2Kind0Row1248,n41SharedConditionalS10A5L7R503J405T2Kind0Row1250,n41SharedConditionalS10A5L7R503J405T2Kind0Row1251,n41SharedConditionalS10A5L7R503J405T2Kind0Row1252,n41SharedConditionalS10A5L7R503J405T2Kind0Row1256,n41SharedConditionalS10A5L7R503J405T2Kind0Row1258,n41SharedConditionalS10A5L7R503J405T2Kind0Row1259,n41SharedConditionalS10A5L7R503J405T2Kind0Row1264]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [1236, 1242, 1245, 1247, 1248, 1250, 1251, 1252, 1256, 1258, 1259, 1264] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1236_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1236 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1236_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1242_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1242 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1242_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1245_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1245 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1245_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1247_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1247 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1247_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1248_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1248 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1248_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1250_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1250 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1250_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1251_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1251 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1251_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1252_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1252 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1252_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1256_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1256 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1256_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1258_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1258 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1258_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1259_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1259 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1259_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1264_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1264 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1264_sub
end ProofLab.Erdos1011N41
