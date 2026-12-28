import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row163 : Erdos1011Row := ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row164 : Erdos1011Row := ⟨[(5, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row167 : Erdos1011Row := ⟨[(13, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row168 : Erdos1011Row := ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row169 : Erdos1011Row := ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row176 : Erdos1011Row := ⟨[(36, (1 : Int)), (172, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row177 : Erdos1011Row := ⟨[(174, (1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (36, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row179 : Erdos1011Row := ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row180 : Erdos1011Row := ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row184 : Erdos1011Row := ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row185 : Erdos1011Row := ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row189 : Erdos1011Row := ⟨[(26, (1 : Int)), (184, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row163,n41SharedConditionalS10A5L7R503J405T2Kind0Row164,n41SharedConditionalS10A5L7R503J405T2Kind0Row167,n41SharedConditionalS10A5L7R503J405T2Kind0Row168,n41SharedConditionalS10A5L7R503J405T2Kind0Row169,n41SharedConditionalS10A5L7R503J405T2Kind0Row176,n41SharedConditionalS10A5L7R503J405T2Kind0Row177,n41SharedConditionalS10A5L7R503J405T2Kind0Row179,n41SharedConditionalS10A5L7R503J405T2Kind0Row180,n41SharedConditionalS10A5L7R503J405T2Kind0Row184,n41SharedConditionalS10A5L7R503J405T2Kind0Row185,n41SharedConditionalS10A5L7R503J405T2Kind0Row189]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [163, 164, 167, 168, 169, 176, 177, 179, 180, 184, 185, 189] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row163_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row163 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row163_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row164_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row164 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row164_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row167_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row167 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row167_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row168_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row168 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row168_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row169_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row169 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row169_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row176_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row176 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row176_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row177_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row177 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row177_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row179_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row179 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row179_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row180_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row180 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row180_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row184_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row184 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row184_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row185_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row185 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row185_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row189_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row189 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row189_sub
end ProofLab.Erdos1011N41
