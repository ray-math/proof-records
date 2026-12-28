import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range245Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range245Table : List Erdos1011PriceWitness := [
  ⟨245, 1, 6, 4, 42⟩,
  ⟨245, 4, 6, 2, 40⟩,
  ⟨245, 5, 6, 4, 66⟩,
  ⟨245, 16, 6, 4, 42⟩,
  ⟨245, 20, 6, 4, 66⟩,
  ⟨245, 32, 6, 6, 42⟩,
  ⟨245, 33, 6, 6, 68⟩,
  ⟨245, 36, 6, 6, 66⟩,
  ⟨245, 37, 4, 6, 82⟩,
  ⟨245, 48, 6, 6, 68⟩,
  ⟨245, 52, 4, 6, 82⟩,
  ⟨245, 64, 6, 6, 42⟩,
  ⟨245, 65, 6, 6, 68⟩,
  ⟨245, 68, 6, 6, 66⟩,
  ⟨245, 69, 4, 6, 82⟩,
  ⟨245, 80, 6, 6, 68⟩,
  ⟨245, 84, 4, 6, 82⟩,
  ⟨245, 96, 4, 8, 62⟩,
  ⟨245, 97, 4, 8, 72⟩,
  ⟨245, 100, 4, 8, 74⟩,
  ⟨245, 101, 4, 8, 76⟩,
  ⟨245, 112, 4, 8, 72⟩,
  ⟨245, 116, 4, 8, 76⟩,
  ⟨245, 128, 6, 6, 42⟩,
  ⟨245, 129, 6, 6, 68⟩,
  ⟨245, 132, 6, 6, 66⟩,
  ⟨245, 133, 4, 6, 82⟩,
  ⟨245, 144, 6, 6, 68⟩,
  ⟨245, 148, 4, 6, 82⟩,
  ⟨245, 160, 4, 8, 62⟩,
  ⟨245, 161, 4, 8, 72⟩,
  ⟨245, 164, 4, 8, 74⟩,
  ⟨245, 165, 4, 8, 76⟩,
  ⟨245, 176, 4, 8, 72⟩,
  ⟨245, 180, 4, 8, 76⟩,
  ⟨245, 192, 4, 8, 62⟩,
  ⟨245, 193, 4, 8, 72⟩,
  ⟨245, 196, 4, 8, 74⟩,
  ⟨245, 197, 4, 8, 76⟩,
  ⟨245, 208, 4, 8, 72⟩,
  ⟨245, 212, 4, 8, 76⟩,
  ⟨245, 224, 3, 8, 62⟩,
  ⟨245, 225, 2, 8, 60⟩,
  ⟨245, 228, 0, 8, 64⟩,
  ⟨245, 240, 2, 8, 60⟩]

theorem erdos1011PriceS9A4L5Range245Keys : erdos1011PriceS9A4L5Range245Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range245Domain 245 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range245Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range245Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range245 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 246) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range245Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range245Keys erdos1011PriceS9A4L5Range245Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range245
