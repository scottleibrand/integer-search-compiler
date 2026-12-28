"""An intentionally expensive binary-classification baseline for the scanner."""
import numpy as np
from sklearn.metrics import confusion_matrix


def select(labels, probabilities):
    """Return the smallest observed cutoff at the best pair of rates."""
    optimum = None
    for cutoff in np.unique(probabilities):
        correct0, wrong1, wrong0, correct1 = confusion_matrix(
            labels, probabilities >= cutoff, labels=[0, 1]
        ).ravel()
        sensitivity = correct1 / max(1, correct1 + wrong0)
        specificity = correct0 / max(1, correct0 + wrong1)
        criterion = (min(sensitivity, specificity), (sensitivity + specificity) / 2)
        if optimum is None or criterion > optimum[0]:
            optimum = (criterion, float(cutoff))
    return optimum[1]
