import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind1Row96 : Erdos1011Row := ⟨[(1900, (1 : Int)), (876, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row97 : Erdos1011Row := ⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row98 : Erdos1011Row := ⟨[(1902, (1 : Int)), (878, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row100 : Erdos1011Row := ⟨[(1909, (1 : Int)), (885, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row101 : Erdos1011Row := ⟨[(1910, (1 : Int)), (886, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row102 : Erdos1011Row := ⟨[(1912, (1 : Int)), (888, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row103 : Erdos1011Row := ⟨[(1913, (1 : Int)), (889, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row104 : Erdos1011Row := ⟨[(1924, (1 : Int)), (900, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row105 : Erdos1011Row := ⟨[(1925, (1 : Int)), (901, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row106 : Erdos1011Row := ⟨[(1926, (1 : Int)), (902, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row107 : Erdos1011Row := ⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row108 : Erdos1011Row := ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind1Row96,n41SharedConditionalS10A5L7R503J405T2Kind1Row97,n41SharedConditionalS10A5L7R503J405T2Kind1Row98,n41SharedConditionalS10A5L7R503J405T2Kind1Row100,n41SharedConditionalS10A5L7R503J405T2Kind1Row101,n41SharedConditionalS10A5L7R503J405T2Kind1Row102,n41SharedConditionalS10A5L7R503J405T2Kind1Row103,n41SharedConditionalS10A5L7R503J405T2Kind1Row104,n41SharedConditionalS10A5L7R503J405T2Kind1Row105,n41SharedConditionalS10A5L7R503J405T2Kind1Row106,n41SharedConditionalS10A5L7R503J405T2Kind1Row107,n41SharedConditionalS10A5L7R503J405T2Kind1Row108]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_eq : n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5 = erdos1011LPSelectRows (coverPreRows 10 7 503 2 (erdos1011CapUniverse 10 7 5) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 5 503)) [96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row96_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row96 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row96_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row97_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row97 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row97_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row98_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row98 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row98_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row100_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row100 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row100_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row101_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row101 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row101_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row102_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row102 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row102_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row103_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row103 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row103_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row104_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row104 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row104_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row105_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row105 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row105_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row106_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row106 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row106_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row107_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row107 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row107_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row108_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row108 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row108_sub
end ProofLab.Erdos1011N41
