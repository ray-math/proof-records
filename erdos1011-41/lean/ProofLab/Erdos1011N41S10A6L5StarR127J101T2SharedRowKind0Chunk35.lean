import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row901 : Erdos1011Row := ⟨[(57, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row902 : Erdos1011Row := ⟨[(58, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row910 : Erdos1011Row := ⟨[(7, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row911 : Erdos1011Row := ⟨[(8, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row912 : Erdos1011Row := ⟨[(67, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row916 : Erdos1011Row := ⟨[(16, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row919 : Erdos1011Row := ⟨[(67, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row920 : Erdos1011Row := ⟨[(68, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row924 : Erdos1011Row := ⟨[(27, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row926 : Erdos1011Row := ⟨[(67, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row927 : Erdos1011Row := ⟨[(68, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row932 : Erdos1011Row := ⟨[(7, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk35 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row901,n41SharedS10A6L5StarR127J101T2Kind0Row902,n41SharedS10A6L5StarR127J101T2Kind0Row910,n41SharedS10A6L5StarR127J101T2Kind0Row911,n41SharedS10A6L5StarR127J101T2Kind0Row912,n41SharedS10A6L5StarR127J101T2Kind0Row916,n41SharedS10A6L5StarR127J101T2Kind0Row919,n41SharedS10A6L5StarR127J101T2Kind0Row920,n41SharedS10A6L5StarR127J101T2Kind0Row924,n41SharedS10A6L5StarR127J101T2Kind0Row926,n41SharedS10A6L5StarR127J101T2Kind0Row927,n41SharedS10A6L5StarR127J101T2Kind0Row932]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk35_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk35 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [901, 902, 910, 911, 912, 916, 919, 920, 924, 926, 927, 932] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk35_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk35, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk35_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row901_sub : n41SharedS10A6L5StarR127J101T2Kind0Row901 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk35_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row901_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row902_sub : n41SharedS10A6L5StarR127J101T2Kind0Row902 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row902_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row910_sub : n41SharedS10A6L5StarR127J101T2Kind0Row910 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row910_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row911_sub : n41SharedS10A6L5StarR127J101T2Kind0Row911 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row911_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row912_sub : n41SharedS10A6L5StarR127J101T2Kind0Row912 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row912_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row916_sub : n41SharedS10A6L5StarR127J101T2Kind0Row916 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row916_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row919_sub : n41SharedS10A6L5StarR127J101T2Kind0Row919 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row919_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row920_sub : n41SharedS10A6L5StarR127J101T2Kind0Row920 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row920_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row924_sub : n41SharedS10A6L5StarR127J101T2Kind0Row924 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row924_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row926_sub : n41SharedS10A6L5StarR127J101T2Kind0Row926 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row926_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row927_sub : n41SharedS10A6L5StarR127J101T2Kind0Row927 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row927_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row932_sub : n41SharedS10A6L5StarR127J101T2Kind0Row932 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row932_sub
end ProofLab.Erdos1011N41
