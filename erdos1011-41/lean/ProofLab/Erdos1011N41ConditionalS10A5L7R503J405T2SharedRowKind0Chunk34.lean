import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row904 : Erdos1011Row := ⟨[(67, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row905 : Erdos1011Row := ⟨[(69, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row906 : Erdos1011Row := ⟨[(79, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row908 : Erdos1011Row := ⟨[(26, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row910 : Erdos1011Row := ⟨[(29, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row911 : Erdos1011Row := ⟨[(67, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row912 : Erdos1011Row := ⟨[(69, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row913 : Erdos1011Row := ⟨[(79, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row916 : Erdos1011Row := ⟨[(37, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row918 : Erdos1011Row := ⟨[(67, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row919 : Erdos1011Row := ⟨[(69, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row920 : Erdos1011Row := ⟨[(79, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row904,n41SharedConditionalS10A5L7R503J405T2Kind0Row905,n41SharedConditionalS10A5L7R503J405T2Kind0Row906,n41SharedConditionalS10A5L7R503J405T2Kind0Row908,n41SharedConditionalS10A5L7R503J405T2Kind0Row910,n41SharedConditionalS10A5L7R503J405T2Kind0Row911,n41SharedConditionalS10A5L7R503J405T2Kind0Row912,n41SharedConditionalS10A5L7R503J405T2Kind0Row913,n41SharedConditionalS10A5L7R503J405T2Kind0Row916,n41SharedConditionalS10A5L7R503J405T2Kind0Row918,n41SharedConditionalS10A5L7R503J405T2Kind0Row919,n41SharedConditionalS10A5L7R503J405T2Kind0Row920]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [904, 905, 906, 908, 910, 911, 912, 913, 916, 918, 919, 920] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row904_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row904 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row904_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row905_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row905 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row905_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row906_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row906 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row906_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row908_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row908 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row908_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row910_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row910 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row910_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row911_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row911 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row911_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row912_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row912 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row912_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row913_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row913 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row913_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row916_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row916 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row916_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row918_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row918 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row918_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row919_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row919 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row919_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row920_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row920 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row920_sub
end ProofLab.Erdos1011N41
