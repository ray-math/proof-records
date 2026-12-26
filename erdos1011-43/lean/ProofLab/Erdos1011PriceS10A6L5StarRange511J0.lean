import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange511J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 229))
def erdos1011PriceS10A6L5StarRange511J0Table : List Erdos1011PriceWitness := [
  ⟨511, 1, 3, 3, 36⟩,
  ⟨511, 2, 3, 3, 36⟩,
  ⟨511, 4, 3, 3, 36⟩,
  ⟨511, 5, 3, 5, 60⟩,
  ⟨511, 8, 3, 3, 36⟩,
  ⟨511, 9, 3, 5, 60⟩,
  ⟨511, 10, 3, 5, 60⟩,
  ⟨511, 16, 3, 3, 36⟩,
  ⟨511, 18, 3, 5, 60⟩,
  ⟨511, 20, 3, 5, 60⟩,
  ⟨511, 32, 3, 3, 36⟩,
  ⟨511, 33, 3, 5, 60⟩,
  ⟨511, 34, 3, 5, 60⟩,
  ⟨511, 36, 3, 5, 60⟩,
  ⟨511, 37, 3, 7, 82⟩,
  ⟨511, 40, 3, 5, 60⟩,
  ⟨511, 41, 3, 7, 82⟩,
  ⟨511, 42, 3, 7, 82⟩,
  ⟨511, 48, 3, 5, 60⟩,
  ⟨511, 50, 3, 7, 82⟩,
  ⟨511, 52, 3, 7, 82⟩,
  ⟨511, 64, 3, 3, 36⟩,
  ⟨511, 65, 3, 5, 60⟩,
  ⟨511, 66, 3, 5, 60⟩,
  ⟨511, 68, 3, 5, 60⟩,
  ⟨511, 69, 3, 7, 82⟩,
  ⟨511, 72, 3, 5, 60⟩,
  ⟨511, 73, 3, 7, 82⟩,
  ⟨511, 74, 3, 7, 82⟩,
  ⟨511, 80, 3, 5, 60⟩,
  ⟨511, 82, 3, 7, 82⟩,
  ⟨511, 84, 3, 7, 82⟩,
  ⟨511, 96, 3, 5, 60⟩,
  ⟨511, 97, 3, 7, 82⟩,
  ⟨511, 98, 3, 7, 82⟩,
  ⟨511, 100, 3, 7, 82⟩,
  ⟨511, 101, 3, 8, 101⟩,
  ⟨511, 104, 3, 7, 82⟩,
  ⟨511, 105, 3, 8, 101⟩,
  ⟨511, 106, 3, 8, 101⟩,
  ⟨511, 112, 3, 7, 82⟩,
  ⟨511, 114, 3, 8, 101⟩,
  ⟨511, 116, 3, 8, 101⟩,
  ⟨511, 128, 3, 3, 36⟩,
  ⟨511, 129, 3, 5, 60⟩,
  ⟨511, 130, 3, 5, 60⟩,
  ⟨511, 132, 3, 5, 60⟩,
  ⟨511, 133, 3, 7, 82⟩,
  ⟨511, 136, 3, 5, 60⟩,
  ⟨511, 137, 3, 7, 82⟩,
  ⟨511, 138, 3, 7, 82⟩,
  ⟨511, 144, 3, 5, 60⟩,
  ⟨511, 146, 3, 7, 82⟩,
  ⟨511, 148, 3, 7, 82⟩,
  ⟨511, 160, 3, 5, 60⟩,
  ⟨511, 161, 3, 7, 82⟩,
  ⟨511, 162, 3, 7, 82⟩,
  ⟨511, 164, 3, 7, 82⟩,
  ⟨511, 165, 3, 8, 101⟩,
  ⟨511, 168, 3, 7, 82⟩,
  ⟨511, 169, 3, 8, 101⟩,
  ⟨511, 170, 3, 8, 101⟩,
  ⟨511, 176, 3, 7, 82⟩,
  ⟨511, 178, 3, 8, 101⟩,
  ⟨511, 180, 3, 8, 101⟩,
  ⟨511, 192, 3, 5, 60⟩,
  ⟨511, 193, 3, 7, 82⟩,
  ⟨511, 194, 3, 7, 82⟩,
  ⟨511, 196, 3, 7, 82⟩,
  ⟨511, 197, 3, 8, 101⟩,
  ⟨511, 200, 3, 7, 82⟩,
  ⟨511, 201, 3, 8, 101⟩,
  ⟨511, 202, 3, 8, 101⟩,
  ⟨511, 208, 3, 7, 82⟩,
  ⟨511, 210, 3, 8, 101⟩,
  ⟨511, 212, 3, 8, 101⟩,
  ⟨511, 224, 3, 7, 82⟩,
  ⟨511, 225, 3, 8, 102⟩,
  ⟨511, 226, 3, 8, 102⟩,
  ⟨511, 228, 3, 8, 102⟩]

theorem erdos1011PriceS10A6L5StarRange511J0Keys : erdos1011PriceS10A6L5StarRange511J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange511J0Domain 511 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange511J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange511J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange511J0 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 229)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange511J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange511J0Keys erdos1011PriceS10A6L5StarRange511J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange511J0
